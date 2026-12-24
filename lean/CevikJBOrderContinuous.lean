/-
  CevikJBOrderContinuous.lean — zero-Mathlib Lean 4.37.1 formalization of the finite/algebraic
  pillars for C. Cevik, arXiv:2612.38015v1, Problem 7.3: spin-factor Jordan core and Lorentz
  cone (Spin3), finite direct-sum max-norm convergence, arbitrary-n rank-one injectivity lemma,
  and exact non-lattice / non-JB witnesses. No Mathlib, no sorry, no native_decide, no axioms.
-/
set_option autoImplicit false

/-! ## 1. Finite sums over `Fin n`, dot products, matrices -/
def dsum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => dsum (fun i => f i.castSucc) + f (Fin.last n)
theorem dsum_succ {n : Nat} (f : Fin (n+1) → Int) :
    dsum f = dsum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl
theorem dsum_congr : ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i = g i) → dsum f = dsum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      rw [dsum_succ, dsum_succ,
        dsum_congr (f := fun i => f i.castSucc) (g := fun i => g i.castSucc) (fun i => h i.castSucc),
        h (Fin.last _)]
theorem dsum_add : ∀ {n : Nat} (f g : Fin n → Int), dsum (fun i => f i + g i) = dsum f + dsum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      rw [dsum_succ, dsum_succ, dsum_succ, dsum_add (f := fun i => f i.castSucc) (g := fun i => g i.castSucc)]; omega
theorem dsum_smul : ∀ {n : Nat} (c : Int) (f : Fin n → Int), dsum (fun i => c * f i) = c * dsum f
  | 0, _, _ => by simp [dsum]
  | _ + 1, c, f => by
      rw [dsum_succ, dsum_succ, dsum_smul (n := _) c (fun i => f i.castSucc)]; grind
theorem dsum_zero : ∀ {n : Nat}, dsum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by rw [dsum_succ, dsum_zero (n := _)]; simp
theorem dsum_swap : ∀ {n : Nat} (f : Fin n → Fin n → Int),
    dsum (fun i => dsum (fun j => f i j)) = dsum (fun j => dsum (fun i => f i j))
  | 0, _ => rfl
  | n + 1, f => by
      have hL : dsum (fun i : Fin (n+1) => dsum (fun j : Fin (n+1) => f i j))
          = dsum (fun i : Fin n => (dsum (fun j : Fin n => f i.castSucc j.castSucc) + f i.castSucc (Fin.last n)))
            + (dsum (fun j : Fin n => f (Fin.last n) j.castSucc) + f (Fin.last n) (Fin.last n)) := rfl
      have hR : dsum (fun j : Fin (n+1) => dsum (fun i : Fin (n+1) => f i j))
          = dsum (fun j : Fin n => (dsum (fun i : Fin n => f i.castSucc j.castSucc) + f (Fin.last n) j.castSucc))
            + (dsum (fun i : Fin n => f i.castSucc (Fin.last n)) + f (Fin.last n) (Fin.last n)) := rfl
      rw [hL, hR, dsum_add, dsum_add, dsum_swap (n := n) (fun i j => f i.castSucc j.castSucc)]; omega
theorem sq_eq_mul (z : Int) : z ^ 2 = z * z := by
  rw [show (2 : Nat) = 1 + 1 from rfl, Int.pow_succ, Int.pow_one]
theorem dsum_sq_nonneg : ∀ {n : Nat} (u : Fin n → Int), 0 ≤ dsum (fun i => u i ^ 2)
  | 0, _ => by show (0 : Int) ≤ 0; exact Int.le_refl 0
  | n + 1, u => by
      have h1 : 0 ≤ dsum (fun i : Fin n => u i.castSucc ^ 2) := dsum_sq_nonneg (fun i => u i.castSucc)
      have h2 : 0 ≤ u (Fin.last n) ^ 2 := Int.sq_nonneg _
      change 0 ≤ dsum (fun i : Fin n => u i.castSucc ^ 2) + u (Fin.last n) ^ 2; omega
theorem dsum_sq_eq_zero : ∀ {n : Nat} (u : Fin n → Int),
    dsum (fun i => u i ^ 2) = 0 → ∀ i, u i = 0
  | 0, _, _, i => Fin.elim0 i
  | n + 1, u, h, i => by
      have h1 : 0 ≤ dsum (fun j : Fin n => u j.castSucc ^ 2) := dsum_sq_nonneg (fun j => u j.castSucc)
      have h2 : 0 ≤ u (Fin.last n) ^ 2 := Int.sq_nonneg _
      have hs : dsum (fun j => u j ^ 2) = dsum (fun j : Fin n => u j.castSucc ^ 2) + u (Fin.last n) ^ 2 := rfl
      rw [hs] at h
      have hl : u (Fin.last n) ^ 2 = 0 := by omega
      have ht : dsum (fun j : Fin n => u j.castSucc ^ 2) = 0 := by omega
      refine Fin.lastCases ?_ ?_ i
      · have hm : u (Fin.last n) * u (Fin.last n) = 0 := by rw [← sq_eq_mul]; exact hl
        exact (Int.mul_eq_zero.mp hm).elim id id
      · intro j; exact dsum_sq_eq_zero (fun j : Fin n => u j.castSucc) ht j
def dot {n : Nat} (u v : Fin n → Int) : Int := dsum (fun i => u i * v i)
theorem dot_comm {n : Nat} (u v : Fin n → Int) : dot u v = dot v u := by
  unfold dot; apply dsum_congr; intro i; grind
theorem dot_self_nonneg {n : Nat} (u : Fin n → Int) : 0 ≤ dot u u := by
  have h : dot u u = dsum (fun i => u i ^ 2) := by unfold dot; apply dsum_congr; intro i; rw [sq_eq_mul]
  rw [h]; exact dsum_sq_nonneg u
theorem dot_self_eq_zero {n : Nat} (u : Fin n → Int) (h : dot u u = 0) : u = fun _ => 0 := by
  funext i
  have h' : dsum (fun j => u j ^ 2) = 0 := by
    rw [← h]; unfold dot; apply dsum_congr; intro j; rw [sq_eq_mul]
  exact dsum_sq_eq_zero u h' i
theorem dot_self_pos {n : Nat} (u : Fin n → Int) (h : u ≠ fun _ => 0) : 0 < dot u u := by
  have h1 : 0 ≤ dot u u := dot_self_nonneg u
  have h2 : dot u u ≠ 0 := fun hh => h (dot_self_eq_zero u hh); omega
theorem dot_comb_left {n : Nat} (a b : Int) (u v w : Fin n → Int) :
    dot (fun i => a * u i + b * v i) w = a * dot u w + b * dot v w := by
  unfold dot
  have h : (fun i => (a * u i + b * v i) * w i) = (fun i => a * (u i * w i) + b * (v i * w i)) := by
    funext i; grind
  rw [h, dsum_add, dsum_smul, dsum_smul]
theorem dot_comb_right {n : Nat} (a b : Int) (w u v : Fin n → Int) :
    dot w (fun i => a * u i + b * v i) = a * dot w u + b * dot w v := by
  rw [dot_comm, dot_comb_left, dot_comm (u := u), dot_comm (v := v)]
theorem dot_sub_left {n : Nat} (u v w : Fin n → Int) :
    dot (fun i => u i - v i) w = dot u w - dot v w := by
  have h : (fun i => u i - v i) = (fun i => (1 : Int) * u i + (-1) * v i) := by funext i; grind
  rw [h, dot_comb_left]; grind
theorem dot_sub_right {n : Nat} (w u v : Fin n → Int) :
    dot w (fun i => u i - v i) = dot w u - dot w v := by
  rw [dot_comm, dot_sub_left, dot_comm (u := u), dot_comm (v := v)]

/-! ## 2. Matrices, quadratic forms, rank-one injectivity (arbitrary n) -/
def matVec {n : Nat} (M : Fin n → Fin n → Int) (x : Fin n → Int) : Fin n → Int :=
  fun i => dsum (fun j => M i j * x j)
def qf {n : Nat} (M : Fin n → Fin n → Int) (x : Fin n → Int) : Int := dot x (matVec M x)
def Sym {n : Nat} (M : Fin n → Fin n → Int) : Prop := ∀ i j, M i j = M j i
def matMul {n : Nat} (M N : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => dsum (fun k => M i k * N k j)
def rankOne {n : Nat} (w : Fin n → Int) : Fin n → Fin n → Int := fun i j => w i * w j
theorem matVec_comb {n : Nat} (M : Fin n → Fin n → Int) (a b : Int) (u v : Fin n → Int) :
    matVec M (fun i => a * u i + b * v i) = fun i => a * matVec M u i + b * matVec M v i := by
  funext i; unfold matVec; exact dot_comb_right a b (fun j => M i j) u v
theorem dot_smul_right {n : Nat} (d : Int) (w x : Fin n → Int) :
    dot x (fun i => d * w i) = d * dot x w := by
  have h : (fun i => d * w i) = (fun i => d * w i + (0 : Int) * w i) := by funext i; grind
  rw [h, dot_comb_right]; grind
theorem dot_matVec_eq_dsum2 {n : Nat} (M : Fin n → Fin n → Int) (u v : Fin n → Int) :
    dot u (matVec M v) = dsum (fun i => dsum (fun j => u i * M i j * v j)) := by
  unfold dot matVec; apply dsum_congr; intro i
  rw [← dsum_smul (c := u i) (f := fun j => M i j * v j)]; apply dsum_congr; intro j; grind
theorem dot_mat_sym {n : Nat} {M : Fin n → Fin n → Int} (hM : Sym M) (u v : Fin n → Int) :
    dot u (matVec M v) = dot v (matVec M u) := by
  rw [dot_matVec_eq_dsum2 M u v, dot_matVec_eq_dsum2 M v u,
      dsum_swap (f := fun j i => v j * M j i * u i)]
  apply dsum_congr; intro i; apply dsum_congr; intro j
  have hij : M i j = M j i := hM i j; grind
theorem qf_comb {n : Nat} {M : Fin n → Fin n → Int} (hM : Sym M) (a b : Int) (u v : Fin n → Int) :
    qf M (fun i => a * u i + b * v i) =
      a ^ 2 * qf M u + 2 * a * b * dot u (matVec M v) + b ^ 2 * qf M v := by
  unfold qf
  rw [matVec_comb M a b u v, dot_comb_left a b u v (fun i => a * matVec M u i + b * matVec M v i),
      dot_comb_right a b u (matVec M u) (matVec M v),
      dot_comb_right a b v (matVec M u) (matVec M v), dot_mat_sym hM u v]; grind
theorem qf_sub {n : Nat} (M N : Fin n → Fin n → Int) (x : Fin n → Int) :
    qf (fun i j => M i j - N i j) x = qf M x - qf N x := by
  unfold qf
  have hm : matVec (fun i j => M i j - N i j) x = fun i => matVec M x i - matVec N x i := by
    funext i; unfold matVec; exact dot_sub_left (fun j => M i j) (fun j => N i j) x
  rw [hm, dot_sub_right]
theorem qf_rankOne {n : Nat} (w x : Fin n → Int) : qf (rankOne w) x = (dot w x) ^ 2 := by
  have hm : matVec (rankOne w) x = fun i => w i * dot w x := by
    funext i; unfold matVec rankOne dot
    rw [← dsum_smul (c := w i) (f := fun j => w j * x j)]; apply dsum_congr; intro j; grind
  unfold qf; rw [hm]
  have h : (fun i => w i * dot w x) = (fun i => dot w x * w i) := by funext i; grind
  rw [h, dot_smul_right, dot_comm w x, sq_eq_mul]
theorem qf_pos_of_eq_matVec {n : Nat} {M : Fin n → Fin n → Int} (hM : Sym M)
    (hPSD : ∀ x, 0 ≤ qf M x) {v x : Fin n → Int}
    (hv : v = matVec M x) (hvne : v ≠ fun _ => 0) : 0 < qf M v := by
  have hA : 0 ≤ qf M v := hPSD v
  by_cases hpos : 0 < qf M v
  · exact hpos
  exfalso
  have hzero : qf M v = 0 := by omega
  have hB : 0 < dot v v := dot_self_pos v hvne
  have hC : 0 ≤ qf M x := hPSD x
  have hBx : dot x (matVec M v) = dot v v := by rw [dot_mat_sym hM x v, ← hv]
  by_cases hC0 : qf M x = 0
  · have hexp := qf_comb hM 1 (-1) x v
    rw [hBx] at hexp
    have hneg : qf M (fun i => (1 : Int) * x i + (-1) * v i) < 0 := by rw [hexp]; grind
    have hp := hPSD (fun i => (1 : Int) * x i + (-1) * v i); omega
  · have hCpos : 0 < qf M x := by omega
    let B := dot v v
    have hBx' : dot x (matVec M v) = B := hBx
    have hexp := qf_comb hM (-B) (qf M x) x v
    rw [hBx'] at hexp
    have hB2 : 0 < B ^ 2 := by
      have hle0 : 0 ≤ B ^ 2 := Int.sq_nonneg B
      have hne0 : B ^ 2 ≠ 0 := by
        intro hh; have hmul : B * B = 0 := by rw [← sq_eq_mul]; exact hh
        exact (Int.mul_eq_zero.mp hmul).elim (by omega) (by omega)
      omega
    have hprod : 0 < B ^ 2 * qf M x := Int.mul_pos hB2 hCpos
    have hneg : qf M (fun i => (-B) * x i + (qf M x) * v i) < 0 := by
      rw [hexp]
      have heq : (-B) ^ 2 * qf M x + 2 * (-B) * qf M x * B + (qf M x) ^ 2 * qf M v
          = -(B ^ 2 * qf M x) := by rw [sq_eq_mul (-B), sq_eq_mul (qf M x), sq_eq_mul B]; grind
      rw [heq]; omega
    have hp := hPSD (fun i => (-B) * x i + (qf M x) * v i); omega
theorem matVec_orth_zero {n : Nat} {M N : Fin n → Fin n → Int} (hMs : Sym M) (hNs : Sym N)
    (hMN : matMul M N = fun _ _ => 0) (x : Fin n → Int) :
    matVec N (matVec M x) = fun _ => 0 := by
  funext i
  have h1 : matVec N (matVec M x) i = dsum (fun j => dsum (fun k => N i j * M j k * x k)) := by
    unfold matVec; apply dsum_congr; intro j
    rw [← dsum_smul (c := N i j) (f := fun k => M j k * x k)]; apply dsum_congr; intro k; grind
  rw [h1, dsum_swap]
  have h2 : dsum (fun k => dsum (fun j => N i j * M j k * x k)) =
      dsum (fun k => (dsum (fun j => M k j * N j i)) * x k) := by
    apply dsum_congr; intro k
    have hR : (dsum (fun j => M k j * N j i)) * x k = dsum (fun j => (M k j * N j i) * x k) := by
      rw [Int.mul_comm, ← dsum_smul (c := x k) (f := fun j => M k j * N j i)]; apply dsum_congr; intro j; grind
    rw [hR]; apply dsum_congr; intro j
    have hnj : N i j = N j i := hNs i j; have hmj : M j k = M k j := hMs j k; grind
  rw [h2]
  have h0 : ∀ k, dsum (fun j => M k j * N j i) = 0 := by
    intro k; have hk := congrFun (congrFun hMN k) i; unfold matMul at hk; exact hk
  have h3 : dsum (fun k => (dsum (fun j => M k j * N j i)) * x k) = 0 := by
    apply Eq.trans (dsum_congr (f := fun k => (dsum (fun j => M k j * N j i)) * x k)
      (g := fun _ => (0 : Int)) (fun k => by rw [h0 k]; grind)); exact dsum_zero
  exact h3
theorem rank_one_inj {n : Nat} (Yp Ym : Fin n → Fin n → Int) (w : Fin n → Int)
    (hYp_sym : Sym Yp) (hYm_sym : Sym Ym)
    (hYp_psd : ∀ x, 0 ≤ qf Yp x) (_hYm_psd : ∀ x, 0 ≤ qf Ym x)
    (horth : matMul Yp Ym = fun _ _ => 0)
    (hle : ∀ z, 0 ≤ qf (fun i j => w i * w j - (Yp i j - Ym i j)) z)
    (x : Fin n → Int) (hwv : dot w (matVec Yp x) = 0) :
    matVec Yp x = fun _ => 0 := by
  by_cases hzero : matVec Yp x = fun _ => 0
  · exact hzero
  exfalso
  have hpos : 0 < qf Yp (matVec Yp x) :=
    qf_pos_of_eq_matVec hYp_sym hYp_psd rfl (fun hh => hzero hh)
  have hYmv : matVec Ym (matVec Yp x) = fun _ => 0 := matVec_orth_zero hYp_sym hYm_sym horth x
  have hYm0 : qf Ym (matVec Yp x) = 0 := by
    unfold qf dot; rw [hYmv]
    apply Eq.trans (dsum_congr (f := fun i => matVec Yp x i * (fun _ => (0 : Int)) i)
      (g := fun _ => (0 : Int)) (fun i => by grind)); exact dsum_zero
  have hle_v := hle (matVec Yp x)
  have hP0 : qf (rankOne w) (matVec Yp x) = 0 := by rw [qf_rankOne, hwv]; grind
  have hsubY : qf (fun i j => Yp i j - Ym i j) (matVec Yp x)
      = qf Yp (matVec Yp x) - qf Ym (matVec Yp x) := qf_sub Yp Ym (matVec Yp x)
  have hsuball : qf (fun i j => w i * w j - (Yp i j - Ym i j)) (matVec Yp x)
      = qf (rankOne w) (matVec Yp x) - qf (fun i j => Yp i j - Ym i j) (matVec Yp x) :=
    qf_sub (rankOne w) (fun i j => Yp i j - Ym i j) (matVec Yp x)
  rw [hsuball, hsubY, hP0, hYm0] at hle_v; omega

/-! ## 3. Spin factor `Spin3 = Int ⊕ Int³`: Jordan core, Lorentz cone, JB norm -/
structure Spin3 where
  a : Int
  u0 : Int
  u1 : Int
  u2 : Int
def spinZero : Spin3 := ⟨0, 0, 0, 0⟩
def spinOne : Spin3 := ⟨1, 0, 0, 0⟩
def spinMul (x y : Spin3) : Spin3 :=
  ⟨x.a * y.a + x.u0 * y.u0 + x.u1 * y.u1 + x.u2 * y.u2,
   x.a * y.u0 + y.a * x.u0, x.a * y.u1 + y.a * x.u1, x.a * y.u2 + y.a * x.u2⟩
def spinSq (x : Spin3) : Spin3 := spinMul x x
def spinAdd (x y : Spin3) : Spin3 := ⟨x.a + y.a, x.u0 + y.u0, x.u1 + y.u1, x.u2 + y.u2⟩
def spinSub (x y : Spin3) : Spin3 := ⟨x.a - y.a, x.u0 - y.u0, x.u1 - y.u1, x.u2 - y.u2⟩
def vecNormSq (x : Spin3) : Int := x.u0 ^ 2 + x.u1 ^ 2 + x.u2 ^ 2
def lorentzCone (x : Spin3) : Prop := 0 ≤ x.a ∧ vecNormSq x ≤ x.a ^ 2
theorem spinMul_comm (x y : Spin3) : spinMul x y = spinMul y x := by
  cases x; cases y; simp only [spinMul]; grind
theorem spinMul_one (x : Spin3) : spinMul x spinOne = x := by
  cases x; simp only [spinMul, spinOne]; grind
theorem spin_jordan (x y : Spin3) :
    spinMul (spinMul (spinSq x) y) x = spinMul (spinSq x) (spinMul y x) := by
  cases x; cases y; simp only [spinMul, spinSq]; grind
theorem cauchy3 (u0 u1 u2 v0 v1 v2 : Int) :
    (u0 * v0 + u1 * v1 + u2 * v2) ^ 2 ≤
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) := by
  have h : (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) -
      (u0 * v0 + u1 * v1 + u2 * v2) ^ 2 =
      (u0 * v1 - u1 * v0) ^ 2 + (u0 * v2 - u2 * v0) ^ 2 + (u1 * v2 - u2 * v1) ^ 2 := by grind
  have h1 : 0 ≤ (u0 * v1 - u1 * v0) ^ 2 := Int.sq_nonneg _
  have h2 : 0 ≤ (u0 * v2 - u2 * v0) ^ 2 := Int.sq_nonneg _
  have h3 : 0 ≤ (u1 * v2 - u2 * v1) ^ 2 := Int.sq_nonneg _
  omega
theorem le_of_sq_le_sq {x c : Int} (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2) : x ≤ c := by
  by_cases hx : x ≤ 0
  · omega
  by_cases hxc : x ≤ c
  · exact hxc
  exfalso
  have h1 : 0 < x - c := by omega
  have h2 : 0 < x + c := by omega
  have hfact : x ^ 2 - c ^ 2 = (x - c) * (x + c) := by grind
  have hpos : 0 < (x - c) * (x + c) := Int.mul_pos h1 h2
  omega
theorem cone_add (x y : Spin3) (hx : lorentzCone x) (hy : lorentzCone y) :
    lorentzCone (spinAdd x y) := by
  obtain ⟨hxa, hxu⟩ := hx
  obtain ⟨hya, hyu⟩ := hy
  constructor
  · simp only [spinAdd]; omega
  have hcs := cauchy3 x.u0 x.u1 x.u2 y.u0 y.u1 y.u2
  have hU0 : 0 ≤ vecNormSq x := by
    have := Int.sq_nonneg x.u0; have := Int.sq_nonneg x.u1; have := Int.sq_nonneg x.u2
    unfold vecNormSq; omega
  have hV0 : 0 ≤ vecNormSq y := by
    have := Int.sq_nonneg y.u0; have := Int.sq_nonneg y.u1; have := Int.sq_nonneg y.u2
    unfold vecNormSq; omega
  have hprod : vecNormSq x * vecNormSq y ≤ x.a ^ 2 * y.a ^ 2 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hxu hV0)
      (Int.mul_le_mul_of_nonneg_left hyu (Int.sq_nonneg x.a))
  have hcs2 : (x.u0 * y.u0 + x.u1 * y.u1 + x.u2 * y.u2) ^ 2 ≤ vecNormSq x * vecNormSq y := by
    simpa only [vecNormSq] using hcs
  have hsquare : (x.u0 * y.u0 + x.u1 * y.u1 + x.u2 * y.u2) ^ 2 ≤ (x.a * y.a) ^ 2 := by
    have h1 : (x.a * y.a) ^ 2 = x.a ^ 2 * y.a ^ 2 := by grind
    rw [h1]; exact Int.le_trans hcs2 hprod
  have hdot : (x.u0 * y.u0 + x.u1 * y.u1 + x.u2 * y.u2 : Int) ≤ x.a * y.a :=
    le_of_sq_le_sq (Int.mul_nonneg hxa hya) hsquare
  have hexp : vecNormSq (spinAdd x y) =
      vecNormSq x + 2 * (x.u0 * y.u0 + x.u1 * y.u1 + x.u2 * y.u2) + vecNormSq y := by
    unfold vecNormSq spinAdd; grind
  have hexp2 : (x.a + y.a) ^ 2 = x.a ^ 2 + 2 * (x.a * y.a) + y.a ^ 2 := by grind
  change vecNormSq (spinAdd x y) ≤ (x.a + y.a) ^ 2
  rw [hexp, hexp2]; omega
theorem cone_trans (x y z : Spin3) (hxy : lorentzCone (spinSub y x)) (hyz : lorentzCone (spinSub z y)) :
    lorentzCone (spinSub z x) := by
  have heq : spinSub z x = spinAdd (spinSub y x) (spinSub z y) := by
    cases x; cases y; cases z; simp only [spinSub, spinAdd]; grind
  rw [heq]; exact cone_add _ _ hxy hyz
theorem lorentz_bound (x y : Spin3) (h : lorentzCone (spinSub y x)) :
    vecNormSq (spinSub y x) ≤ (y.a - x.a) ^ 2 := h.2
def iabs (z : Int) : Int := if 0 ≤ z then z else -z
theorem iabs_sq (z : Int) : iabs z ^ 2 = z ^ 2 := by unfold iabs; split <;> grind
theorem spin_norm_axiom (a u0 u1 u2 s : Int) (hs : s ^ 2 = u0 ^ 2 + u1 ^ 2 + u2 ^ 2) :
    (a ^ 2 + (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)) + 2 * iabs a * s = (iabs a + s) ^ 2 := by
  rw [← hs]; have hi : iabs a ^ 2 = a ^ 2 := iabs_sq a; grind

/-! ## 4. Finite direct-sum max norm: coordinatewise zero convergence -/
def maxFin : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => Nat.max (maxFin (fun i => f i.castSucc)) (f (Fin.last m))
theorem le_maxFin : ∀ {m : Nat} (f : Fin m → Nat) (i : Fin m), f i ≤ maxFin f
  | 0, _, i => Fin.elim0 i
  | m + 1, f, i => by
      refine Fin.lastCases ?_ ?_ i
      · exact Nat.le_max_right _ _
      · intro j
        exact Nat.le_trans (le_maxFin (fun j : Fin m => f j.castSucc) j) (Nat.le_max_left _ _)
theorem maxFin_le : ∀ {m : Nat} (f : Fin m → Nat) (c : Nat), (∀ i, f i ≤ c) → maxFin f ≤ c
  | 0, _, c, _ => Nat.zero_le c
  | m + 1, f, c, h => by
      have h1 : maxFin (fun i : Fin m => f i.castSucc) ≤ c :=
        maxFin_le (fun i => f i.castSucc) c (fun i => h i.castSucc)
      have h2 : f (Fin.last m) ≤ c := h (Fin.last m)
      change Nat.max (maxFin (fun i : Fin m => f i.castSucc)) (f (Fin.last m)) ≤ c
      rw [Nat.max_le]; exact ⟨h1, h2⟩
theorem maxFin_eq_zero {m : Nat} (f : Fin m → Nat) : maxFin f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i; have := le_maxFin f i; omega
  · intro h; apply Nat.le_antisymm _ (Nat.zero_le _)
    apply maxFin_le f 0; intro i; rw [h i]; omega
theorem maxFin_mono {m : Nat} (f g : Fin m → Nat) (h : ∀ i, f i ≤ g i) : maxFin f ≤ maxFin g :=
  maxFin_le f (maxFin g) (fun i => Nat.le_trans (h i) (le_maxFin g i))
theorem maxFin_coord_bound {m : Nat} {x : Nat → Fin m → Nat} {e : Nat → Nat}
    (h : ∀ k i, x k i ≤ e k) (k : Nat) : maxFin (x k) ≤ e k :=
  maxFin_le (x k) (e k) (h k)
theorem maxFin_eventually_zero {m : Nat} (x : Nat → Fin m → Nat)
    (h : ∀ i, ∃ N, ∀ k, N ≤ k → x k i = 0) :
    ∃ N, ∀ k, N ≤ k → maxFin (x k) = 0 := by
  let N : Fin m → Nat := fun i => Classical.choose (h i)
  have hN : ∀ i, ∀ k, N i ≤ k → x k i = 0 := fun i => Classical.choose_spec (h i)
  refine ⟨maxFin N, ?_⟩
  intro k hk; apply (maxFin_eq_zero (x k)).mpr; intro i
  exact hN i k (Nat.le_trans (le_maxFin N i) hk)

/-! ## 5. Exact non-lattice and non-JB witnesses -/
def qf2 (m00 m01 m10 m11 x0 x1 : Int) : Int :=
  x0 * (m00 * x0 + m01 * x1) + x1 * (m10 * x0 + m11 * x1)
/-- `2 E11 - [[1,1],[1,-1]] = [[1,-1],[-1,1]] ≥ 0`, yet `e1ᵀ [[1,1],[1,-1]] e1 = 1 > 0`. -/
theorem non_lattice_trap :
    (∀ x0 x1 : Int, 0 ≤ qf2 1 (-1) (-1) 1 x0 x1) ∧ 0 < qf2 1 1 1 (-1) 1 0 := by
  constructor
  · intro x0 x1
    have h : qf2 1 (-1) (-1) 1 x0 x1 = (x0 - x1) ^ 2 := by unfold qf2; grind
    rw [h]; exact Int.sq_nonneg _
  · decide
def l1Norm (x : Spin3) : Int := iabs x.a + iabs x.u0 + iabs x.u1 + iabs x.u2
/-- On `R ⊕ ℓ¹₂` (coordinates `(a,u0,u1,0)`), the JB axiom `‖x²‖ = ‖x‖²` fails at
    `x = (1,1,1,0)`: `‖x‖ = 3`, `‖x²‖ = 7 ≠ 9`; also `‖x²‖ ≤ ‖x²+y²‖` fails at
    `y = (1,-1,-1,0)`: `7 > 6`. -/
theorem non_JB_witness :
    l1Norm ⟨1, 1, 1, 0⟩ = 3 ∧ l1Norm (spinSq ⟨1, 1, 1, 0⟩) = 7 ∧
    l1Norm (spinAdd (spinSq ⟨1, 1, 1, 0⟩) (spinSq ⟨1, -1, -1, 0⟩)) = 6 := by
  decide
