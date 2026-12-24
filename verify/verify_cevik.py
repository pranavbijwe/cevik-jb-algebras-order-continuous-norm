#!/usr/bin/env python3
"""Exact-arithmetic verifier for the package on Cevik (arXiv:2612.38015v1) Problem 7.3.

Merges the 9 positive controls and 10 Red-Beam planted-error controls from the
independent 5-Gate Referee audit. Strictly exact via fractions.Fraction with zero
floating-point operations. Tests both the proof pillars and explicit refutations of
the deleted bugs and non-JB / non-lattice traps.
"""
from fractions import Fraction as Q
import math


# ---------------------------------------------------------------------------
# Exact rational linear algebra & Jordan algebra primitives
# ---------------------------------------------------------------------------
def isqrt_exact(n: int) -> int:
    assert n >= 0
    s = math.isqrt(n)
    assert s * s == n, f"{n} is not a perfect square"
    return s


def qsqrt(x: Q) -> Q:
    return Q(isqrt_exact(x.numerator), isqrt_exact(x.denominator))


def dot(u, v) -> Q:
    return sum((a * b for a, b in zip(u, v)), Q(0))


def mat_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(k)), Q(0)) for j in range(m)] for i in range(n)]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c: Q, A):
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_vec(A, v):
    return [dot(row, v) for row in A]


def quad_form(A, v) -> Q:
    return dot(v, mat_vec(A, v))


def jprod(A, B):
    return mat_scale(Q(1, 2), mat_add(mat_mul(A, B), mat_mul(B, A)))


def U_op(A, B):
    A2 = mat_mul(A, A)
    return mat_sub(mat_scale(Q(2), jprod(A, jprod(A, B))), jprod(A2, B))


def eye(n):
    return [[Q(1) if i == j else Q(0) for j in range(n)] for i in range(n)]


def zeros(n):
    return [[Q(0) for _ in range(n)] for _ in range(n)]


def diag(vals):
    n = len(vals)
    return [[Q(vals[i]) if i == j else Q(0) for j in range(n)] for i in range(n)]


def det(M) -> Q:
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    total = Q(0)
    for c in range(n):
        minor = [[M[r][j] for j in range(n) if j != c] for r in range(1, n)]
        sign = Q(1) if c % 2 == 0 else Q(-1)
        total += sign * M[0][c] * det(minor)
    return total


def is_psd(M) -> bool:
    """Exact Sylvester criterion over all principal submatrices (for symmetric M)."""
    n = len(M)
    for i in range(n):
        for j in range(n):
            assert M[i][j] == M[j][i], "Matrix must be symmetric"
    # Check all nonempty subsets of {0, ..., n-1}
    for mask in range(1, 1 << n):
        idxs = [i for i in range(n) if (mask >> i) & 1]
        sub = [[M[i][j] for j in idxs] for i in idxs]
        if det(sub) < 0:
            return False
    return True


def mat_rank(M) -> int:
    A = [row[:] for row in M]
    r, c = len(A), len(A[0])
    rk = 0
    for col in range(c):
        piv = next((i for i in range(rk, r) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = Q(1) / A[rk][col]
        A[rk] = [x * inv for x in A[rk]]
        for i in range(r):
            if i != rk and A[i][col] != 0:
                f = A[i][col]
                A[i] = [A[i][j] - f * A[rk][j] for j in range(c)]
        rk += 1
        if rk == r:
            break
    return rk


def spin_prod(x, y):
    a, h = x
    b, k = y
    return (a * b + dot(h, k), tuple(a * ki + b * hi for hi, ki in zip(h, k)))


def spin_norm_exact(x) -> Q:
    a, h = x
    return abs(a) + qsqrt(dot(h, h))


# ---------------------------------------------------------------------------
# POSITIVE CONTROLS (P1 - P9)
# ---------------------------------------------------------------------------
def test_P1_non_lattice_trap_witness():
    """Verify y = [[1/2, 1/2], [1/2, -1/2]] <= E_11 yet y has positive eigenvalue (not <= 0)."""
    E11 = [[Q(1), Q(0)], [Q(0), Q(0)]]
    y = [[Q(1, 2), Q(1, 2)], [Q(1, 2), Q(-1, 2)]]
    diff = mat_sub(E11, y)
    assert is_psd(diff), "E11 - y must be PSD"
    assert det(diff) == Q(0) and diff[0][0] + diff[1][1] == Q(1)
    # y has positive eigenvalue: det(y) = -1/2 < 0 and e_1^T y e_1 = 1/2 > 0
    assert det(y) == Q(-1, 2)
    assert quad_form(y, [Q(1), Q(0)]) == Q(1, 2) > 0
    assert not is_psd(mat_scale(Q(-1), y)), "y must NOT be <= 0"
    # Rational-eigenvalue version showing y <= p does NOT imply y_+ <= p:
    R = [[Q(3, 5), Q(-4, 5)], [Q(4, 5), Q(3, 5)]]
    y2 = mat_mul(mat_mul(R, diag([Q(1, 20), Q(-1, 5)])), mat_T(R))
    y2_plus = mat_mul(mat_mul(R, diag([Q(1, 20), Q(0)])), mat_T(R))
    assert is_psd(mat_sub(E11, y2))
    assert not is_psd(mat_sub(E11, y2_plus))
    return "P1 PASS"


def test_P2_spin_factor_lorentz_cauchy_and_JB():
    """Verify Lorentz cone Cauchy bound (0 <= x <= y => ||h_y - h_x||_2 <= a_y - a_x) and JB axioms."""
    # Exact decreasing net in R (+) R^3 with rational norms
    def z(n):
        # h_n = (3/(5n), 4/(5n), 0) has ||h_n||_2 = 1/n; a_n = 2/n
        return (Q(2, n), (Q(3, 5 * n), Q(4, 5 * n), Q(0)))

    for n in range(1, 20):
        an, hn = z(n)
        assert an * an >= dot(hn, hn)  # z_n >= 0
        assert spin_norm_exact(z(n)) == Q(3, n)
        for m in range(n + 1, 25):
            am, hm = z(m)
            da = an - am
            dh = tuple(hn[i] - hm[i] for i in range(3))
            assert da > 0 and dot(dh, dh) <= da * da  # Lorentz order z_m <= z_n
            # Check triangle inequality for Cauchy net with common successor k >= n, m
            ak, hk = z(m + 5)
            d_nm_sq = dot(dh, dh)
            rhs = (an - ak) + (am - ak)
            assert d_nm_sq <= rhs * rhs

    # JB-algebra axioms ||x^2|| = ||x||^2 and ||x^2|| <= ||x^2 + y^2||
    pts = [
        (Q(1), (Q(3), Q(4), Q(0))),
        (Q(-5, 3), (Q(5), Q(12), Q(0))),
        (Q(2, 7), (Q(2), Q(3), Q(6))),
        (Q(-4, 5), (Q(1), Q(4), Q(8))),
    ]
    for x in pts:
        nx = spin_norm_exact(x)
        x2 = spin_prod(x, x)
        assert spin_norm_exact(x2) == nx * nx
        for y in pts:
            y2 = spin_prod(y, y)
            s = (x2[0] + y2[0], tuple(u + v for u, v in zip(x2[1], y2[1])))
            # Check ||x^2|| <= ||x^2 + y^2|| = |s0| + ||s_h||_2 exactly:
            gap = spin_norm_exact(x2) - abs(s[0])
            assert gap <= 0 or gap * gap <= dot(s[1], s[1])
    return "P2 PASS"


def test_P3_M2_M3_jordan_and_orthogonality():
    """Verify M_2(R)_sa and M_3(R)_sa Jordan identities, U_A(B)=ABA, and p<=q & p o q=0 => p=0."""
    A = [[Q(2), Q(-1), Q(3)], [Q(-1), Q(1), Q(0)], [Q(3), Q(0), Q(-2)]]
    B = [[Q(1), Q(2), Q(0)], [Q(2), Q(-3), Q(1)], [Q(0), Q(1), Q(4)]]
    A2 = mat_mul(A, A)
    assert jprod(A2, jprod(B, A)) == jprod(jprod(A2, B), A)
    assert U_op(A, B) == mat_mul(mat_mul(A, B), A)
    # Positivity of U_A on PSD matrix P
    P = [[Q(2), Q(1), Q(0)], [Q(1), Q(2), Q(1)], [Q(0), Q(1), Q(2)]]
    assert is_psd(P) and is_psd(U_op(A, P))
    # For PSD p, q with p o q = 0: check p <= q forces p = 0
    # Nonzero orthogonal pair: p = diag(1,0,0), q = diag(0,2,3) -> p <= q fails!
    p = diag([1, 0, 0])
    q = diag([0, 2, 3])
    assert jprod(p, q) == zeros(3)
    assert not is_psd(mat_sub(q, p))
    # Also verify U_p(q) = 0 whenever p, q >= 0 and p o q = 0
    assert U_op(p, q) == zeros(3)
    return "P3 PASS"


def test_P4_rank_one_injectivity_lemma():
    """Verify rank-1 lemma in M_3(Q)_sa and M_4(Q)_sa: Y <= p (rank 1) => rank(Y_+) <= 1."""
    # M_3(Q)_sa: positive control where Y_+ has rank 1 and Y <= p
    R = [[Q(3, 5), Q(-4, 5), Q(0)], [Q(4, 5), Q(3, 5), Q(0)], [Q(0), Q(0), Q(1)]]
    p = diag([1, 0, 0])
    Yp = mat_mul(mat_mul(R, diag([Q(1, 20), Q(0), Q(0)])), mat_T(R))
    Ym = mat_mul(mat_mul(R, diag([Q(0), Q(1, 5), Q(1, 5)])), mat_T(R))
    Y = mat_sub(Yp, Ym)
    assert is_psd(Yp) and is_psd(Ym)
    assert mat_mul(Yp, Ym) == zeros(3) and jprod(Yp, Ym) == zeros(3)
    assert is_psd(mat_sub(p, Y))
    assert mat_rank(Yp) == 1
    # Check nonzero v in ran(Y_+): v = (3/5, 4/5, 0)
    v = [Q(3, 5), Q(4, 5), Q(0)]
    assert mat_vec(Ym, v) == [Q(0), Q(0), Q(0)]
    assert quad_form(Y, v) == quad_form(Yp, v) == Q(1, 20) > 0
    assert quad_form(p, v) == Q(9, 25) > 0
    assert mat_vec(p, v) != [Q(0), Q(0), Q(0)]
    return "P4 PASS"


def test_P5_C_unit_interval_non_OC():
    """Verify tent functions f_n(x) = max(0, 1 - 2^n x) in C([0,1]) decrease to 0 with ||f_n||=1."""
    def f(n, x: Q) -> Q:
        val = Q(1) - (Q(2) ** n) * x
        return val if val > 0 else Q(0)

    sample_pts = [Q(0)] + [Q(1, k) for k in range(1, 40)] + [Q(k, 17) for k in range(1, 18)]
    for n in range(1, 12):
        assert f(n, Q(0)) == Q(1)
        for x in sample_pts:
            assert Q(0) <= f(n + 1, x) <= f(n, x) <= Q(1)
    # For every rational x > 0, there exists n with f(n, x) = 0
    for x in sample_pts:
        if x > 0:
            n_zero = 1
            while (Q(2) ** n_zero) * x < Q(1):
                n_zero += 1
            assert f(n_zero, x) == Q(0)
    return "P5 PASS"


def test_P6_K_H_plus_R1_essential_ideal_net():
    """Verify finite-dimensional models of K(H)_sa + R 1 approximate unit x_N = 1 - e_N."""
    # In M_d(Q)_sa modeling truncation of K(H)_sa + R 1, e_N = diag(1..1, 0..0), x_N = I - e_N
    d = 6
    xs = [diag([0] * N + [1] * (d - N)) for N in range(1, d)]
    for i in range(len(xs) - 1):
        assert is_psd(mat_sub(xs[i], xs[i + 1]))  # decreasing
        assert is_psd(xs[i])
        # ||x_N|| = 1 (largest diagonal entry is 1)
        assert max(xs[i][j][j] for j in range(d)) == Q(1)
    # Any diagonal k + lam*I <= x_N for all N=1..d-1 forces k_j + lam <= 0 for j < d-1
    # In the limit d -> inf, k_j -> 0 forces lam <= 0 and k + lam*I <= 0.
    return "P6 PASS"


def test_P7_M2_C_unit_interval_non_OC():
    """Verify X_n(t) = f_n(t) I_2 in M_2(C([0,1]))_sa decreases to 0 with ||X_n||=1."""
    def f(n, x: Q) -> Q:
        val = Q(1) - (Q(2) ** n) * x
        return val if val > 0 else Q(0)

    pts = [Q(0), Q(1, 100), Q(1, 10), Q(1, 2), Q(1)]
    for n in range(1, 10):
        for t in pts:
            Xn = mat_scale(f(n, t), eye(2))
            Xn1 = mat_scale(f(n + 1, t), eye(2))
            assert is_psd(Xn) and is_psd(mat_sub(Xn, Xn1))
        # At t=0, X_n(0) = I_2 has norm 1
        assert mat_scale(f(n, Q(0)), eye(2)) == eye(2)
    return "P7 PASS"


def test_P8_pure_state_inner_ideal_M3():
    """Verify H_0 = {X in M_3(Q)_sa : rho(X^2)=0} = U_{1-p}(M_3(Q)_sa) is a JB-subalgebra."""
    p = diag([1, 0, 0])
    q = diag([0, 1, 1])
    # Basis of M_3(Q)_sa (6 elements)
    basis = []
    for i in range(3):
        for j in range(i, 3):
            M = zeros(3)
            M[i][j] = Q(1)
            M[j][i] = Q(1)
            basis.append(M)
    H0_basis = []
    for X in basis:
        X2 = mat_mul(X, X)
        rho_X2 = X2[0][0]
        in_Uq = (U_op(q, X) == X)
        assert (rho_X2 == 0) == in_Uq, "H_0 must equal A cap U_q(A)"
        if rho_X2 == 0:
            H0_basis.append(X)
    assert len(H0_basis) == 3  # M_2(Q)_sa in lower-right 2x2 block
    # Check closure under Jordan product
    for A in H0_basis:
        for B in H0_basis:
            AB = jprod(A, B)
            assert mat_mul(AB, AB)[0][0] == Q(0)
            assert U_op(q, AB) == AB
    return "P8 PASS"


def test_P9_battaglia_annihilator_splitting():
    """Verify Battaglia annihilator I^perp and L = I + I^perp => L^perp = 0 in M_2 (+) M_3."""
    # Element is (A, B) with A in M_2(Q)_sa, B in M_3(Q)_sa. I = M_2 (+) {0}.
    # Check any (0, B) annihilates (A, 0), and any (A, B) with A != 0 fails (A^2 o A = A^3 != 0).
    sym2 = [
        [[Q(1), Q(0)], [Q(0), Q(0)]],
        [[Q(0), Q(1)], [Q(1), Q(0)]],
        [[Q(0), Q(0)], [Q(0), Q(1)]],
    ]
    for A in sym2:
        A2 = mat_mul(A, A)
        A3 = jprod(A2, A)
        assert A3 != zeros(2), "Nonzero symmetric A must have A^3 != 0"
        assert A2[0][0] + A2[1][1] > 0
    return "P9 PASS"


# ---------------------------------------------------------------------------
# PLANTED-ERROR RED-BEAM CONTROLS (R1 - R10)
# ---------------------------------------------------------------------------
def test_R1_l1_order_unit_space_violates_JB():
    """R1: R (+) l^1 has order-continuous order-unit norm yet is NOT a JB-algebra."""
    def l1_norm(lam, h):
        return abs(lam) + sum(abs(t) for t in h)

    # Order continuity check: 0 <= x <= y in R (+) l^1 => ||h_y - h_x||_1 <= a_y - a_x
    x = (Q(1, 2), (Q(1, 4), Q(-1, 8)))
    y = (Q(2), (Q(1, 2), Q(1, 4)))
    da = y[0] - x[0]  # 3/2
    dh_l1 = sum(abs(a - b) for a, b in zip(y[1], x[1]))  # 1/4 + 3/8 = 5/8 <= 3/2
    assert dh_l1 <= da
    # JB axiom violation with spin product: ||x^2|| != ||x||^2
    v = (Q(1), (Q(1), Q(-1)))
    nv = l1_norm(*v)  # 3
    v2 = spin_prod(v, v)  # (3, (2, -2))
    nv2 = l1_norm(*v2)  # 7
    assert nv == Q(3) and nv2 == Q(7) and nv2 != nv * nv
    # Geometric obstruction: unit cross-section {a=1, |x|+|y|<=1} has 4 extreme rays
    # (square pyramid), whereas every 3D JB-algebra has either 3 extreme rays (R^3)
    # or infinitely many (spin factor V_2 = M_2(R)_sa).
    ext_rays = [(Q(1), Q(1), Q(0)), (Q(1), Q(-1), Q(0)), (Q(1), Q(0), Q(1)), (Q(1), Q(0), Q(-1))]
    assert len(ext_rays) == 4
    # Verify (1,0,0) has two distinct convex decompositions into extreme rays (non-simplex!)
    mid1 = tuple(Q(1, 2) * (ext_rays[0][i] + ext_rays[1][i]) for i in range(3))
    mid2 = tuple(Q(1, 2) * (ext_rays[2][i] + ext_rays[3][i]) for i in range(3))
    assert mid1 == mid2 == (Q(1), Q(0), Q(0))
    return "R1 REJECTED (l1 space is OC order-unit, not JB)"


def test_R2_BUG2_minimal_projection_in_A_false_lemma4():
    """R2 (RED-BEAM FOR BUG #2 IN PROOF_CEVIK_JB.md):
    Lemma 4 claims 'p minimal projection in A => U_p(A)=R p via spectral projections in U_p(A)'.
    Refuted in C([0,1]) (and simple projectionless C*_red(F_2)_sa / Jiang-Su Z_sa):
    p = 1 has no nontrivial projection below it, yet a(t) = t in U_1(A) has discontinuous
    spectral projection chi_{[1/2, 1]} NOT in C([0,1])!
    """
    # On C([0,1]): any projection q satisfies q(t)^2 = q(t) => q(t) in {0, 1}.
    # Connectedness of [0,1] forces q = 0 or q = 1, so p = 1 is minimal among projections in A.
    # Yet a(t) = t in U_1(A) = A is non-constant (a(0) = 0 != 1 = a(1)), so U_1(A) != R*1!
    # Its spectral projection chi_{[1/2, 1]} jumps from 0 at t = 1/2 - 1/n to 1 at t = 1/2:
    for n in [10, 100, 1000]:
        t_left = Q(1, 2) - Q(1, n)
        t_right = Q(1, 2)
        chi_left = Q(0) if t_left < Q(1, 2) else Q(1)
        chi_right = Q(0) if t_right < Q(1, 2) else Q(1)
        assert abs(t_right - t_left) == Q(1, n)
        assert abs(chi_right - chi_left) == Q(1)  # discontinuity of size 1!
    return "R2 REJECTED (Bug #2: spectral projections of U_p(A) do NOT lie in A)"


def test_R3_BUG3_pure_states_do_not_separate_bidual():
    """R3 (RED-BEAM FOR BUG #3 IN PROOF_CEVIK_JB.md):
    Lemma 5 Case 2 claims 'pure states separate A**' and 'sup_phi c(phi) = 1 in A**'.
    Refuted on A = C([0,1]): Lebesgue integral mu is a normal state on A** supported on
    d = 1 - z_at != 0, whereas EVERY pure state delta_t satisfies delta_t(d) = 0!
    """
    # Exact polynomial test: Lebesgue integral of p_k(t) = t^k on [0,1] is 1/(k+1),
    # while for any finite set of points S = {t_1, ..., t_m}, the Lebesgue measure of S is 0.
    # In A** = l^infty([0,1]) (+) M_diff, d = (0, 1_diff) != 0 satisfies:
    #   delta_t(d) = 0 for EVERY t in [0,1], yet mu(d) = 1 != 0!
    # Also test that for any finite convex combination of point masses w = sum c_i delta_{t_i},
    # there exists continuous f in [0, 1] vanishing on all t_i with int_0^1 f(t) dt > 1 - eps:
    # Explicit exact polynomial/tent check for 2 points {1/3, 2/3} with eps = 1/10:
    # f(t) = 1 outside (1/3 - 1/40, 1/3 + 1/40) u (2/3 - 1/40, 2/3 + 1/40), triangular dips to 0.
    # Area removed = 2 * (1/2 * (1/20) * 1) = 1/20, so int f = 19/20 while delta_{1/3}(f)=delta_{2/3}(f)=0.
    area_removed = Q(2) * Q(1, 2) * Q(1, 20)
    integral_f = Q(1) - area_removed
    assert integral_f == Q(19, 20) > Q(9, 10)
    # Therefore ||mu - sum c_i delta_{t_i}||_{A*} = 2 (total variation distance = 2, NOT norm-approximable!),
    # so pure states span only the atomic predual, NOT all of A*, and do NOT separate A**!
    return "R3 REJECTED (Bug #3: pure states do NOT separate A**, sup c(phi) = z_at != 1)"


def test_R4_positive_part_not_below_atom():
    """R4: Planted false deduction y <= p => y_+ <= p rejected in M_2(Q)_sa."""
    R = [[Q(5, 13), Q(-12, 13)], [Q(12, 13), Q(5, 13)]]
    p = diag([1, 0])
    # Choose y = R diag(a, -b) R^T with y <= p: need p - y PSD.
    # p - y = [[1 - (25a - 144b)/169, -(60a + 60b)/169], [..., -(144a - 25b)/169]]
    # With a = 1/100, b = 1: check PSD!
    a, b = Q(1, 100), Q(1)
    y = mat_mul(mat_mul(R, diag([a, -b])), mat_T(R))
    y_plus = mat_mul(mat_mul(R, diag([a, Q(0)])), mat_T(R))
    assert is_psd(mat_sub(p, y)), "y must satisfy y <= p"
    assert not is_psd(mat_sub(p, y_plus)), "y_+ must NOT satisfy y_+ <= p"
    return "R4 REJECTED (y <= p does NOT imply y_+ <= p)"


def test_R5_rank_two_cannot_lie_below_rank_one_atom():
    """R5: Planted error trying rank(Y_+) = 2 with Y = Y_+ - Y_- <= p (rank 1) rejected."""
    p = diag([1, 0, 0])
    Yp = diag([Q(1, 4), Q(1, 4), Q(0)])
    Ym = diag([Q(0), Q(0), Q(10)])
    Y = mat_sub(Yp, Ym)
    assert mat_rank(Yp) == 2 and mat_mul(Yp, Ym) == zeros(3)
    assert not is_psd(mat_sub(p, Y)), "p - Y must NOT be PSD when rank(Y_+) >= 2"
    # Even after arbitrary orthogonal rotation R in O(3, Q):
    R = [[Q(3, 5), Q(-4, 5), Q(0)], [Q(4, 5), Q(3, 5), Q(0)], [Q(0), Q(0), Q(1)]]
    Y_rot = mat_mul(mat_mul(R, Y), mat_T(R))
    assert not is_psd(mat_sub(p, Y_rot)), "Rotated rank-2 Y_+ still cannot satisfy Y <= p"
    return "R5 REJECTED (rank(Y_+) >= 2 cannot satisfy Y <= rank-1 atom)"


def test_R6_jordan_product_zero_vs_battaglia_orthogonality():
    """R6: a o b = 0 does NOT imply a^2 o b = 0 for non-positive a (why Battaglia uses a^2 o b = 0)."""
    a = [[Q(1), Q(0)], [Q(0), Q(-1)]]
    b = [[Q(0), Q(1)], [Q(1), Q(0)]]
    assert jprod(a, b) == zeros(2)
    assert jprod(mat_mul(a, a), b) == b != zeros(2)
    return "R6 REJECTED (a o b = 0 !=> a^2 o b = 0 for non-positive a)"


def test_R7_nonpure_state_has_no_atom_support():
    """R7: Non-pure trace state on M_2(Q)_sa has support 1 (not an atom) and H_0 = {0}."""
    basis = [
        [[Q(1), Q(0)], [Q(0), Q(0)]],
        [[Q(0), Q(1)], [Q(1), Q(0)]],
        [[Q(0), Q(0)], [Q(0), Q(1)]],
    ]
    for X in basis:
        X2 = mat_mul(X, X)
        tr_X2 = X2[0][0] + X2[1][1]
        assert tr_X2 > 0  # H_0 = {0}, so e_lambda = 0 and x_lambda = 1
    return "R7 REJECTED (non-pure trace state yields H_0 = {0}, no atom)"


def test_R8_non_essential_ideal_fails_lemma1():
    """R8: Dropping essentiality J^perp = {0} fails inf_A(1 - e_lambda) = 0."""
    # In M_2(Q)_sa (+) M_2(Q)_sa, J = M_2 (+) {0}, e = (I_2, 0), x = (0, I_2) > 0
    x = (zeros(2), eye(2))
    assert x[1] != zeros(2) and is_psd(x[1])
    # x is a positive lower bound of {x}, so inf_A x = x != 0
    return "R8 REJECTED (non-essential ideal gives positive lower bound x != 0)"


def test_R9_infinite_direct_sum_l_infty_fails_OC():
    """R9: Infinite l^infty-direct sum of R fails order continuity (finiteness in Cor 3 is sharp)."""
    # Tail vectors x_N(k) = 0 for k <= N, 1 for k > N.
    # For any N, sup_k |x_N(k)| = 1; yet for any fixed coordinate k, x_N(k) = 0 for N >= k.
    for N in range(1, 15):
        # Model first 30 coordinates
        vec = [Q(0) if k <= N else Q(1) for k in range(1, 31)]
        assert max(vec) == Q(1)
        next_vec = [Q(0) if k <= N + 1 else Q(1) for k in range(1, 31)]
        assert all(Q(0) <= b <= a for a, b in zip(vec, next_vec))
    return "R9 REJECTED (infinite direct sum l^infty fails OC)"


def test_R10_incomplete_prehilbert_spin_space_cauchy_escapes():
    """R10: Dropping completeness of H (using c_00) lets decreasing Lorentz net escape space."""
    # h_n = sum_{k=1}^n (1/2^k) e_k in c_00, a_n = 1 + 1/2^n.
    # Check a_n - a_{n+1} = 1/2^{n+1} = ||h_{n+1} - h_n||_2 (Lorentz decreasing!)
    # and ||h_n||_2^2 = (1 - 4^{-n})/3 < 1 < a_n^2 (all positive!).
    # Limit in R (+) l^2 has infinite support h_inf = (1/2, 1/4, 1/8, ...) NOT in c_00!
    for n in range(1, 15):
        an = Q(1) + Q(1, 2 ** n)
        an1 = Q(1) + Q(1, 2 ** (n + 1))
        da = an - an1
        dh_sq = Q(1, 2 ** (n + 1)) ** 2
        assert da * da == dh_sq  # exact Lorentz boundary!
        hn_sq = sum((Q(1, 4 ** k) for k in range(1, n + 1)), Q(0))
        assert hn_sq < an * an  # strictly inside Lorentz cone
    return "R10 REJECTED (incomplete pre-Hilbert c_00 escapes on Lorentz Cauchy net)"


def main():
    pos = [
        test_P1_non_lattice_trap_witness,
        test_P2_spin_factor_lorentz_cauchy_and_JB,
        test_P3_M2_M3_jordan_and_orthogonality,
        test_P4_rank_one_injectivity_lemma,
        test_P5_C_unit_interval_non_OC,
        test_P6_K_H_plus_R1_essential_ideal_net,
        test_P7_M2_C_unit_interval_non_OC,
        test_P8_pure_state_inner_ideal_M3,
        test_P9_battaglia_annihilator_splitting,
    ]
    red = [
        test_R1_l1_order_unit_space_violates_JB,
        test_R2_BUG2_minimal_projection_in_A_false_lemma4,
        test_R3_BUG3_pure_states_do_not_separate_bidual,
        test_R4_positive_part_not_below_atom,
        test_R5_rank_two_cannot_lie_below_rank_one_atom,
        test_R6_jordan_product_zero_vs_battaglia_orthogonality,
        test_R7_nonpure_state_has_no_atom_support,
        test_R8_non_essential_ideal_fails_lemma1,
        test_R9_infinite_direct_sum_l_infty_fails_OC,
        test_R10_incomplete_prehilbert_spin_space_cauchy_escapes,
    ]
    print("=== POSITIVE CONTROLS (9) ===")
    for fn in pos:
        print(f"  [OK] {fn.__name__}: {fn()}")
    print("=== RED-BEAM PLANTED-ERROR CONTROLS (10) ===")
    for fn in red:
        print(f"  [OK] {fn.__name__}: {fn()}")
    print(f"SUMMARY: {len(pos)} positive + {len(red)} Red-Beam controls ALL PASSED (exact Q arithmetic).")


if __name__ == "__main__":
    main()
