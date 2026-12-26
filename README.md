# Complete Characterization of Unital JB-Algebras with Order-Continuous JB-Norm

**Complete resolution of Problem 7.3 (unital JB-algebra part) of Cüneyt Çevik**, *Nets in vector metric spaces: the iterated limit axiom, order continuity and net completions*, arXiv:2612.38015v1 (December 22, 2026).

**Sole human author:** Pranav Bijwe (MIT License). See the transparent AI disclosure below.

## Main theorem

Let $`A`$ be a unital JB-algebra with unit $`1`$, JB-norm $`\lVert\cdot\rVert`$, and positive cone $`A_+ = \{a^2 : a \in A\}`$. Then $`\lVert\cdot\rVert`$ is **order continuous** if and only if $`A`$ is isometrically Jordan-isomorphic to a finite direct sum of finite-dimensional simple JB-algebras and spin factors.

## Problem 7.3 statement (verbatim) and scope note

> *"Which order unit norms are order continuous? For unital JB-algebras [11], are the finite direct sums of finite-dimensional algebras and spin factors the only examples?"*

**Scope Note.** This repository completely resolves the **unital JB-algebra part** (the second question). The first question, for general order-unit spaces, is genuinely different: general order-unit spaces admit non-JB examples with order-continuous order-unit norms, such as the generalized spin factor $`\mathbb{R} \oplus \ell^1`$ (verified to fail the JB-algebra axioms in `verify/verify_cevik.py`). Thus the Jordan-algebra structure is essential to the classification theorem. The phrase "finite direct sums of finite-dimensional algebras" in the question coincides with "finite direct sums of finite-dimensional simple JB-algebras" because finite-dimensional JB-algebras decompose into finitely many simple summands.

## 10-line proof summary

1. **No proper essential closed ideal (Lemma 1).** If $`J \subsetneq A`$ is a norm-closed Jordan ideal with Topping–Battaglia annihilator $`J^\perp = \{a \in A : a^2 \circ s = 0\ \forall s \in J\} = \{0\}`$, take an approximate unit $`(e_\lambda)`$ of $`J`$ and set $`x_\lambda = 1 - e_\lambda`$. Then $`\lVert x_\lambda\rVert = 1`$ (otherwise $`1 \in J`$), while any lower bound $`y \in A`$ is shown to satisfy $`y \le 0`$ using pure states, Shirshov–Cohn ($`U_p(q)=0`$ for $`p,q \ge 0`$, $`p \circ q = 0`$), and Cauchy–Schwarz; hence $`\inf_A x_\lambda = 0`$, contradicting order continuity.
2. **Every closed ideal splits (Corollary 2).** The weak*-closure of a closed ideal $`I`$ in $`A^{**}`$ is $`c \circ A^{**}`$ for a central projection $`c`$ (HOS 4.3.6); one proves $`I^\perp = \{a : c \circ a = 0\}`$ and applies Lemma 1 to $`L = I + I^\perp`$.
3. **Finite direct sum of simple summands (Corollary 3).** An infinite sequence of nonzero pairwise orthogonal closed ideals would force, for a finite partial sum $`x`$, $`\lVert e - x\rVert \ge \lVert U_{e-p_F}(e-x)\rVert = 1`$, contradicting that the sum ideal is the closure of its algebraic direct sum. Splitting terminates finitely, and order continuity passes to each summand.
4. **Open-projection obstruction (Lemma 4).** If simple $`A`$ is infinite-dimensional and not a spin factor, choose a pure state $`\rho`$ with support atom $`p = s(\rho)`$ and minimal central support $`c_0`$; set $`q = 1 - p`$. By Edwards' open-projection theorem, $`H_0 = \{a : \rho(a^2)=0\} = A \cap U_q(A^{**})`$ has an approximate identity $`(e_\lambda)`$ converging weak* to $`q`$; then $`x_\lambda = 1-e_\lambda`$ decreases to $`p`$ weak*, with $`\rho(x_\lambda)=1`$ and $`\lVert x_\lambda\rVert=1`$.
5. **Pure-state central-support dichotomy.** Either every pure state $`\phi`$ has $`c(\phi)=c_0`$ (Case 1), or some pure state has $`c(\rho_1) \ne c_0`$ (Case 2).
6. **Case 1.** The factor representation $`\pi_0(a) = c_0 \circ a`$ is an isometric order embedding (simplicity + HOS 3.4.3) onto a weak*-dense subalgebra of an atomic Type I JBW-factor $`M_0 = c_0 \circ A^{**}`$ containing $`p`$.
7. **Atomic Type I alternatives.** $`M_0`$ is finite-dimensional (impossible), a spin factor (then weak*-density plus reflexivity gives $`\pi_0(A) = M_0`$, so $`A`$ is a spin factor), or $`B(H)_{\mathrm{sa}}`$ with $`\dim H = \infty`$.
8. **Rank-one injectivity (Case 1(iii)).** In the matrix case, $`\pi_0(A) \cap K(H)_{\mathrm{sa}} = \{0\}`$; any lower bound $`y \le x_\lambda`$ gives $`Y = \pi_0(y) \le p`$, and with $`Y = Y_+ - Y_- \le p`$ where $`p`$ has rank one, $`Y_+,Y_- \ge 0`$, $`Y_+Y_- = 0`$, one gets $`\Vert p v\Vert`$ injective on $`\mathrm{ran}(Y_+)`$, so $`\dim \mathrm{ran}(Y_+) \le 1`$; hence $`Y_+ \in K(H)_{\mathrm{sa}}`$ and $`Y_+ = 0`$, so $`y \le 0`$, contradicting order continuity.
9. **Case 2.** With $`c = c(\rho_1) \perp c_0`$, $`\pi_1(a) = c \circ a`$ is an isometric order embedding and $`\pi_1(x_\lambda) \to 0`$ weak*, so any lower bound $`y \le x_\lambda`$ satisfies $`\pi_1(y) \le 0`$, hence $`y \le 0`$, again contradicting order continuity.
10. **Sufficiency.** Finite-dimensional JB-algebras have compact order intervals, so decreasing nets with infimum zero converge in norm; spin factors $`\mathbb{R} \oplus H`$ satisfy the Lorentz Cauchy estimate $`\lVert h_\gamma - h_{\gamma'}\rVert \le a_\gamma - a_{\gamma'}`$, making $`(h_\gamma)`$ Cauchy and the scalar part converge; finite direct sums carry the max norm, so coordinatewise norm convergence implies norm convergence.

## Verification summary

All checks are exact, offline, and reproducible.

| Check | Scope | Result |
| --- | --- | --- |
| Lean 4.37.1 standalone audit | `lean/CevikJBOrderContinuous.lean`, zero Mathlib | PASS: 45 theorems, 0 warnings, 0 sorry, 0 custom axioms, 0 `native_decide`, `uninhabited_structures=[]` |
| Spin-factor Jordan core | `spinMul_comm`, `spinMul_one`, `spin_jordan` on `Spin3 = Int ⊕ Int³` | All proved |
| Lorentz cone / Cauchy | `cauchy3`, `le_of_sq_le_sq`, `cone_add`, `cone_trans`, `lorentz_bound` | All proved |
| Finite direct-sum max norm | `le_maxFin`, `maxFin_le`, `maxFin_eq_zero`, `maxFin_mono`, `maxFin_coord_bound`, `maxFin_eventually_zero` | All proved for arbitrary finite index |
| Rank-one injectivity lemma | arbitrary $`n`$, `Fin n → Int` matrices, PSD quadratic forms, `rank_one_inj` | Proved |
| Exact witnesses | `non_lattice_trap` in $`M_2(\mathbb{Z})`$, `non_JB_witness` on $`\mathbb{R} \oplus \ell^1_2`$ | Proved by `decide` |
| Exact rational verifier | `verify/verify_cevik.py`, pure `fractions.Fraction`, zero floats | PASS in < 1 s: 9 positive + 10 Red-Beam controls |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/CevikJBOrderContinuous.lean`, zero Mathlib):** defines finite sums, dot products, symmetric matrices, quadratic forms, and rank-one matrices over `Fin n → Int`, and proves the arbitrary-$`n`$ rank-one injectivity lemma (`qf_pos_of_eq_matVec`, `matVec_orth_zero`, `rank_one_inj`), the spin-factor Jordan algebra `Spin3` (`spinMul_comm`, `spinMul_one`, `spin_jordan`), Lorentz cone closure/transitivity and squared Cauchy/norm bounds (`cauchy3`, `cone_add`, `cone_trans`, `lorentz_bound`, `spin_norm_axiom`), finite direct-sum max-norm order-continuity lemmas for arbitrary finite index (`le_maxFin`, `maxFin_le`, `maxFin_eq_zero`, `maxFin_mono`, `maxFin_coord_bound`, `maxFin_eventually_zero`), and the exact non-lattice and non-JB witnesses (`non_lattice_trap` in $`M_2(\mathbb{Z})`$, `non_JB_witness` on $`\mathbb{R} \oplus \ell^1_2`$).
- **Proved in prose / verified computationally outside Lean 4:** Lean 4 does **not** define infinite-dimensional unital JB-algebras, JBW-algebras, the bidual $`A^{**}`$, order-continuous norms, approximate units, pure states, Topping–Battaglia annihilators, or the infinite-dimensional classification steps in [`PROOF.md`](PROOF.md) (Lemma 1, Corollaries 2–3, Lemma 4, and Cases 1–2 citing Hanche-Olsen–Størmer 3.2.4, 3.4.3, 3.5.4, 3.6.2, 4.3.6, 4.4.3, 4.6.2, 4.6.4, 7.2.2, 7.5.11, Edwards' open-projection theorem, and the atomic Type I JBW-factor classification). Those infinite-dimensional functional-analytic steps are proved in [`PROOF.md`](PROOF.md), and finite-dimensional sanity and Red-Beam controls are verified in [`verify/verify_cevik.py`](verify/verify_cevik.py).

## Reproduce

```bash
bash verify/replay.sh
```

This runs the deterministic Lean 4 audit (strict warnings, `autoImplicit false`, bounded axioms, anti-vacuity) and the standalone exact rational verifier; it exits `0` iff all checks pass.

## Repository layout

- `PROOF.md` — complete publication-grade proof of the theorem.
- `README.md` — overview, verbatim statement, proof summary, verification table.
- `lean/CevikJBOrderContinuous.lean` — zero-Mathlib Lean 4.37.1 formalization of finite/algebraic pillars.
- `verify/verify_cevik.py` — exact `fractions.Fraction` standalone verifier (9 positive + 10 Red-Beam controls).
- `verify/audit_lean.py` — deterministic Lean audit tool.
- `verify/replay.sh` — one-command replay.

## Transparent AI disclosure

This repository was produced by a human-directed AI workflow.

- **Human author and maintainer:** Pranav Bijwe (sole human author, MIT License).
- **Gemini 4 Neon:** orchestration, Essential-Ideal Approximate-Unit reduction, isolated 5-Gate Blind Skeptical Referee verification, and the exhaustive pure-state central-support dichotomy repair.
- **DeepSeek:** Topping–Battaglia annihilator and Edwards open-projection proof assembly, standalone Lean 4 core formalization, and verification packaging.

The finite-dimensional and algebraic pillars are machine-checked by the standalone Lean 4.37.1 file and exact rational verifier, while the infinite-dimensional JB/JBW-algebra proof is presented in [`PROOF.md`](PROOF.md).

## Citation

C. Çevik, *Nets in vector metric spaces: the iterated limit axiom, order continuity and net completions*, arXiv:2612.38015v1 (2026), Problem 7.3.

H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Pitman, 1984.

C. M. Edwards, *Multipliers of JB-algebras*, Math. Ann. 249 (1980), 265–272.

M. Neal, *Inner ideals and facial structure of the quasi-state space of a JB-algebra*, J. Funct. Anal. 173 (2000), 284–307.
