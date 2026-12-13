#!/usr/bin/env python3
"""Layer 1 rigorous verifier: AST (0,0,0) zero-float exact-Q and FLINT-Arb certificates.

Proves and certifies:
  1. Exact AST zero-float self-audit (0 float literals, 0 float() calls, 0 float-lib imports).
  2. Theorem 2 (Audenaert-Kittaneh Conjecture 2 refutation for all p > 2, q = 2):
     - Exact Q witnesses for g_{p,2}(Z, Y) < 0 at p in {5/2, 3, 4, 6}.
     - FLINT-Arb direct weighted in-betweenness violation ||Y - M_p(t; X, Y)||_2 > ||Y - X||_2.
  3. Theorem 3 (Schatten-q rigidity for all q != 2, p > 1):
     - Exact Q witnesses for g_{2,1} < 0, g_{2,4} < 0, g_{2,inf} < 0.
     - FLINT-Arb witnesses for (p, q) in {(5/4, 1), (3/2, 3/2), (2, 3), (5/4, inf)}
       plus direct weighted in-betweenness violations ||Y - M_p(t; X, Y)||_q > ||Y - X||_q.
  4. Theorem 4 (Exact Euclidean lower threshold p_* and p < p_* refutation):
     - Rigorous FLINT-Arb interval certification of p_* in (p_-, p_+) (width 10^{-20})
       using the analytic uniqueness of the single interior local maximum y_hi of h_p(y)
       on (y_peak, inf) and strict monotonicity dQ/dp > 0 on {y > 1, alpha*y > 1}.
     - Exact Q witnesses for q = 2 at p = 1/6 < p_* and p = -1.
     - FLINT-Arb witnesses for q = 2 at p = 0 (log-Euclidean) across q in {1, 2, 4, inf},
       plus direct weighted in-betweenness violations.
  5. Theorem 5 (Universal UIN monotonicity at p = 1/2 and operator-norm threshold p_op):
     - Rigorous FLINT-Arb certification of p_op solving ((1-p)/p)^(1-p) = 2 (width 10^{-20}).
     - Exact Q witness for q = inf at p = 1/4 < p_op plus direct in-betweenness violation.
     - Exact Q verification of the p = 1/2 algebraic identity and SOS decomposition.
"""

import ast
from fractions import Fraction
from pathlib import Path
import sys
import flint

flint.ctx.prec = 256  # 256-bit (~77 decimal digits) outward-rounded Arb balls


def check_ast_zero_float(filepath: Path) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, banned_imports) for filepath."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    float_literals = 0
    float_calls = 0
    banned_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned:
                banned_imports += 1
    return (float_literals, float_calls, banned_imports)


def q_to_arb(q: Fraction) -> flint.arb:
    return flint.arb(q.numerator) / flint.arb(q.denominator)


def arb_pow(base: flint.arb, exp: flint.arb) -> flint.arb:
    assert base > 0, f"arb_pow requires strictly positive base, got {base}"
    return base ** exp


def sym2_eigh_arb(a11: flint.arb, a12: flint.arb, a22: flint.arb):
    """Rigorous Arb eigendecomposition of 2x2 real symmetric matrix [[a11, a12], [a12, a22]]."""
    tr = a11 + a22
    diff = a11 - a22
    disc = diff * diff + flint.arb(4) * a12 * a12
    assert disc > 0, "Requires distinct eigenvalues for smooth spectral projector enclosure"
    sdisc = disc.sqrt()
    lam1 = (tr + sdisc) / flint.arb(2)
    lam2 = (tr - sdisc) / flint.arb(2)
    p11 = (a11 - lam2) / sdisc
    p22 = (a22 - lam2) / sdisc
    p12 = a12 / sdisc
    q11 = flint.arb(1) - p11
    q22 = flint.arb(1) - p22
    q12 = -p12
    return lam1, lam2, (p11, p12, p22), (q11, q12, q22)


def sym2_pow_arb(a11: flint.arb, a12: flint.arb, a22: flint.arb, r: flint.arb):
    lam1, lam2, P1, P2 = sym2_eigh_arb(a11, a12, a22)
    assert lam1 > 0 and lam2 > 0, "Matrix must be strictly positive definite"
    l1r = arb_pow(lam1, r)
    l2r = arb_pow(lam2, r)
    return (
        l1r * P1[0] + l2r * P2[0],
        l1r * P1[1] + l2r * P2[1],
        l1r * P1[2] + l2r * P2[2],
    )


def sym2_exp_arb(a11: flint.arb, a12: flint.arb, a22: flint.arb):
    lam1, lam2, P1, P2 = sym2_eigh_arb(a11, a12, a22)
    e1 = lam1.exp()
    e2 = lam2.exp()
    return (
        e1 * P1[0] + e2 * P2[0],
        e1 * P1[1] + e2 * P2[1],
        e1 * P1[2] + e2 * P2[2],
    )


def schatten_q_norm_arb(m11: flint.arb, m12: flint.arb, m22: flint.arb, q_tag):
    """Rigorous Arb Schatten-q norm of 2x2 symmetric matrix M."""
    lam1, lam2, _, _ = sym2_eigh_arb(m11, m12, m22)
    s1 = abs(lam1)
    s2 = abs(lam2)
    if q_tag == "inf":
        if s1 > s2:
            return s1
        if s2 > s1:
            return s2
        raise AssertionError("Ambiguous operator norm tie")
    q_arb = q_to_arb(q_tag)
    if q_tag == Fraction(1):
        return s1 + s2
    if q_tag == Fraction(2):
        return (m11 * m11 + flint.arb(2) * m12 * m12 + m22 * m22).sqrt()
    return arb_pow(arb_pow(s1, q_arb) + arb_pow(s2, q_arb), flint.arb(1) / q_arb)


def certify_inbetweenness_violation_arb(
    z_q: Fraction, y1_q: Fraction, y2_q: Fraction, c_q: Fraction, s_q: Fraction,
    p_q: Fraction, q_tag, t_q: Fraction
) -> flint.arb:
    """Given Z = diag(1, z), Y = U diag(y1, y2) U^T, construct X = ((Z^p - (1-t)Y^p)/t)^{1/p} > 0
    (or log-Euclidean when p = 0) so that M_p(t; X, Y) = Z, and certify ||Y - Z||_q > ||Y - X||_q."""
    assert c_q * c_q + s_q * s_q == Fraction(1), "(c, s) must be exact Pythagorean"
    assert z_q > 0 and y1_q > 0 and y2_q > 0 and Fraction(0) < t_q < Fraction(1)
    z = q_to_arb(z_q)
    y1 = q_to_arb(y1_q)
    y2 = q_to_arb(y2_q)
    c = q_to_arb(c_q)
    s = q_to_arb(s_q)
    t = q_to_arb(t_q)
    one = flint.arb(1)
    c2, s2, cs = c * c, s * s, c * s
    Y11 = y1 * c2 + y2 * s2
    Y22 = y1 * s2 + y2 * c2
    Y12 = (y1 - y2) * cs

    if p_q == Fraction(0):
        lz1, lz2 = flint.arb(0), z.log()
        ly1, ly2 = y1.log(), y2.log()
        lY11 = ly1 * c2 + ly2 * s2
        lY22 = ly1 * s2 + ly2 * c2
        lY12 = (ly1 - ly2) * cs
        lX11 = (lz1 - (one - t) * lY11) / t
        lX22 = (lz2 - (one - t) * lY22) / t
        lX12 = (-(one - t) * lY12) / t
        X11, X12, X22 = sym2_exp_arb(lX11, lX12, lX22)
    else:
        p = q_to_arb(p_q)
        zp = arb_pow(z, p)
        yp1 = arb_pow(y1, p)
        yp2 = arb_pow(y2, p)
        Yp11 = yp1 * c2 + yp2 * s2
        Yp22 = yp1 * s2 + yp2 * c2
        Yp12 = (yp1 - yp2) * cs
        Xp11 = (one - (one - t) * Yp11) / t
        Xp22 = (zp - (one - t) * Yp22) / t
        Xp12 = (-(one - t) * Yp12) / t
        assert Xp11 > 0 and (Xp11 * Xp22 - Xp12 * Xp12) > 0, "X^p not strictly PD"
        X11, X12, X22 = sym2_pow_arb(Xp11, Xp12, Xp22, one / p)
        # Re-verify M_p(t; X, Y) == Z via Arb enclosure
        Xpr11, Xpr12, Xpr22 = sym2_pow_arb(X11, X12, X22, p)
        M11, M12, M22 = sym2_pow_arb(
            t * Xpr11 + (one - t) * Yp11,
            t * Xpr12 + (one - t) * Yp12,
            t * Xpr22 + (one - t) * Yp22,
            one / p,
        )
        tol = flint.arb(1) / flint.arb(10**40)
        assert abs(M11 - one) < tol
        assert abs(M12) < tol
        assert abs(M22 - z) < tol

    d_YZ = schatten_q_norm_arb(Y11 - one, Y12, Y22 - z, q_tag)
    d_YX = schatten_q_norm_arb(Y11 - X11, Y12 - X12, Y22 - X22, q_tag)
    excess = d_YZ - d_YX
    assert excess > 0, f"Expected ||Y-Z||_q > ||Y-X||_q, got excess={excess}"
    return excess


def exact_g_q2_int_p(z: Fraction, y1: Fraction, y2: Fraction, c: Fraction, s: Fraction, p: int) -> Fraction:
    assert c * c + s * s == Fraction(1)
    assert z > 0 and y1 > 0 and y2 > 0 and z != Fraction(1)
    c2, s2 = c * c, s * s
    Y11 = y1 * c2 + y2 * s2
    Y22 = y1 * s2 + y2 * c2
    Y12 = (y1 - y2) * c * s
    if p > 0:
        zp, yp1, yp2 = z ** p, y1 ** p, y2 ** p
        L22 = Fraction(1, p) / (z ** (p - 1))
    else:
        zp = Fraction(1) / (z ** (-p))
        yp1 = Fraction(1) / (y1 ** (-p))
        yp2 = Fraction(1) / (y2 ** (-p))
        L22 = Fraction(1, p) * (z ** (1 - p))
    Yp11 = yp1 * c2 + yp2 * s2
    Yp22 = yp1 * s2 + yp2 * c2
    Yp12 = (yp1 - yp2) * c * s
    L11 = Fraction(1, p)
    L12 = (Fraction(1) - z) / (Fraction(1) - zp)
    return (
        (Fraction(1) - Y11) * L11 * (Fraction(1) - Yp11)
        + (z - Y22) * L22 * (zp - Yp22)
        + Fraction(2) * L12 * Y12 * Yp12
    )


def exact_g_q2_halfint_5_2(u: Fraction, v: Fraction, c: Fraction, s: Fraction) -> Fraction:
    """Exact Q formula for p = 5/2 with z = u^2, y1 = 1, y2 = v^2."""
    assert c * c + s * s == Fraction(1)
    assert u > 0 and v > 0 and u != Fraction(1)
    z, zp = u * u, u ** 5
    y1, y2 = Fraction(1), v * v
    yp1, yp2 = Fraction(1), v ** 5
    c2, s2 = c * c, s * s
    Y11 = y1 * c2 + y2 * s2
    Y22 = y1 * s2 + y2 * c2
    Y12 = (y1 - y2) * c * s
    Yp11 = yp1 * c2 + yp2 * s2
    Yp22 = yp1 * s2 + yp2 * c2
    Yp12 = (yp1 - yp2) * c * s
    L11 = Fraction(2, 5)
    L22 = Fraction(2, 5) / (u ** 3)
    L12 = (Fraction(1) - z) / (Fraction(1) - zp)
    return (
        (Fraction(1) - Y11) * L11 * (Fraction(1) - Yp11)
        + (z - Y22) * L22 * (zp - Yp22)
        + Fraction(2) * L12 * Y12 * Yp12
    )


def exact_g_q2_inv_int_r(a: Fraction, b1: Fraction, b2: Fraction, c: Fraction, s: Fraction, r: int) -> Fraction:
    """Exact Q formula for p = 1/r (integer r >= 2) with Z = diag(1, a^r), Y = U diag(b1^r, b2^r) U^T."""
    assert c * c + s * s == Fraction(1)
    assert a >= 0 and b1 > 0 and b2 >= 0 and a != Fraction(1)
    c2, s2 = c * c, s * s
    B11 = b1 * c2 + b2 * s2
    B22 = b1 * s2 + b2 * c2
    B12 = (b1 - b2) * c * s
    br1, br2 = b1 ** r, b2 ** r
    Br11 = br1 * c2 + br2 * s2
    Br22 = br1 * s2 + br2 * c2
    Br12 = (br1 - br2) * c * s
    L11 = Fraction(r)
    L22 = Fraction(r) * (a ** (r - 1))
    L12 = (Fraction(1) - a ** r) / (Fraction(1) - a)
    return (
        (Fraction(1) - Br11) * L11 * (Fraction(1) - B11)
        + (a ** r - Br22) * L22 * (a - B22)
        + Fraction(2) * L12 * B12 * Br12
    )


def certify_theorem2():
    print("[1/5] Certifying Theorem 2 (Audenaert-Kittaneh Conjecture 2 refutation for p > 2, q = 2)...")
    # Exact-Q check of the printed Theorem 2 identity (eq. thm2-exact) for integer p in {3, 4, 5}
    for p_id in (3, 4, 5):
        z_id = Fraction(1, 10)
        s2_id = z_id / Fraction(2)
        zp_id = z_id ** p_id
        lhs_id = (
            (s2_id * s2_id) / Fraction(p_id)
            + (Fraction(1, p_id) / (z_id ** (p_id - 1))) * (z_id - s2_id) * (zp_id - s2_id)
            + Fraction(2) * ((Fraction(1) - z_id) / (Fraction(1) - zp_id)) * s2_id * (Fraction(1) - s2_id)
        )
        rhs_id = (
            -(Fraction(1, 4 * p_id) / (z_id ** (p_id - 3)))
            + z_id * (
                ((Fraction(1) - z_id) / (Fraction(1) - zp_id)) * (Fraction(1) - z_id / Fraction(2))
                + Fraction(3, 4 * p_id) * z_id
            )
        )
        assert lhs_id == rhs_id, f"Theorem 2 exact identity mismatch at p={p_id}: {lhs_id} != {rhs_id}"
    cases_int = [
        (3, Fraction(1, 8), Fraction(1), Fraction(1, 1000), Fraction(99, 101), Fraction(20, 101), Fraction(999, 1000)),
        (4, Fraction(1, 4), Fraction(1), Fraction(1, 1000), Fraction(12, 13), Fraction(5, 13), Fraction(99, 100)),
        (6, Fraction(1, 4), Fraction(1), Fraction(1, 1000), Fraction(15, 17), Fraction(8, 17), Fraction(9999, 10000)),
    ]
    for p, z, y1, y2, c, s, t in cases_int:
        g = exact_g_q2_int_p(z, y1, y2, c, s, p)
        assert g < 0, f"Expected g < 0 for p={p}, got {g}"
        ex = certify_inbetweenness_violation_arb(z, y1, y2, c, s, Fraction(p), Fraction(2), t)
        print(f"  EXACT Q PASS p={p}: g < 0, Arb ||Y-M_p(t)||_2 - ||Y-X||_2 > {ex.lower()}")

    u, v = Fraction(1, 10), Fraction(1, 1000)
    c, s = Fraction(899, 901), Fraction(60, 901)
    g52 = exact_g_q2_halfint_5_2(u, v, c, s)
    assert g52 < 0
    ex52 = certify_inbetweenness_violation_arb(
        u * u, Fraction(1), v * v, c, s, Fraction(5, 2), Fraction(2), Fraction(9999999, 10000000)
    )
    print(f"  EXACT Q PASS p=5/2: g < 0, Arb ||Y-M_{{5/2}}(t)||_2 - ||Y-X||_2 > {ex52.lower()}")


def certify_theorem3():
    print("[2/5] Certifying Theorem 3 (Schatten-q rigidity for all q != 2, p > 1)...")
    # (a) Exact Q for q = 1, p = 2
    z, y1, y2, c, s = Fraction(1, 100), Fraction(2), Fraction(1, 100), Fraction(12, 13), Fraction(5, 13)
    c2, s2 = c * c, s * s
    Y11, Y22, Y12 = y1 * c2 + y2 * s2, y1 * s2 + y2 * c2, (y1 - y2) * c * s
    Yp11 = y1 * y1 * c2 + y2 * y2 * s2
    Yp22 = y1 * y1 * s2 + y2 * y2 * c2
    Yp12 = (y1 * y1 - y2 * y2) * c * s
    D11 = Fraction(1, 2) * (Fraction(1) - Yp11)
    D22 = (Fraction(1, 2) / z) * (z * z - Yp22)
    D12 = -(Fraction(1) / (Fraction(1) + z)) * Yp12
    M11, M22, M12 = Fraction(1) - Y11, z - Y22, -Y12
    detM = M11 * M22 - M12 * M12
    num_q1 = (M11 - M22) * (D11 - D22) + Fraction(4) * M12 * D12
    assert detM < 0 and num_q1 < 0, f"Expected detM<0 and num_q1<0, got {detM}, {num_q1}"
    ex_q1 = certify_inbetweenness_violation_arb(z, y1, y2, c, s, Fraction(2), Fraction(1), Fraction(999999, 1000000))
    print(f"  EXACT Q PASS (q=1, p=2): detM < 0, num < 0, Arb excess > {ex_q1.lower()}")

    # (b) Exact Q for q = 4, p = 2: G_4(M) = M^3
    z4, y1_4, y2_4, c4, s4 = Fraction(1, 500), Fraction(1, 2), Fraction(1, 1000), Fraction(12, 13), Fraction(5, 13)
    c2, s2 = c4 * c4, s4 * s4
    Y11, Y22, Y12 = y1_4 * c2 + y2_4 * s2, y1_4 * s2 + y2_4 * c2, (y1_4 - y2_4) * c4 * s4
    Yp11 = y1_4 * y1_4 * c2 + y2_4 * y2_4 * s2
    Yp22 = y1_4 * y1_4 * s2 + y2_4 * y2_4 * c2
    Yp12 = (y1_4 * y1_4 - y2_4 * y2_4) * c4 * s4
    D11 = Fraction(1, 2) * (Fraction(1) - Yp11)
    D22 = (Fraction(1, 2) / z4) * (z4 * z4 - Yp22)
    D12 = -(Fraction(1) / (Fraction(1) + z4)) * Yp12
    M11, M22, M12 = Fraction(1) - Y11, z4 - Y22, -Y12
    M2_11 = M11 * M11 + M12 * M12
    M2_12 = M12 * (M11 + M22)
    M2_22 = M12 * M12 + M22 * M22
    M3_11 = M2_11 * M11 + M2_12 * M12
    M3_12 = M2_11 * M12 + M2_12 * M22
    M3_22 = M2_12 * M12 + M2_22 * M22
    g_q4 = M3_11 * D11 + M3_22 * D22 + Fraction(2) * M3_12 * D12
    assert M3_22 > 0 and g_q4 < 0
    ex_q4 = certify_inbetweenness_violation_arb(z4, y1_4, y2_4, c4, s4, Fraction(2), Fraction(4), Fraction(9999999, 10000000))
    print(f"  EXACT Q PASS (q=4, p=2): (M^3)_22 > 0, g < 0, Arb excess > {ex_q4.lower()}")

    # (c) Exact Q for q = inf, p = 2
    z_i, y1_i, y2_i, c_i, s_i = Fraction(1, 500), Fraction(1, 2), Fraction(1, 1000), Fraction(12, 13), Fraction(5, 13)
    c2, s2 = c_i * c_i, s_i * s_i
    Y11, Y22, Y12 = y1_i * c2 + y2_i * s2, y1_i * s2 + y2_i * c2, (y1_i - y2_i) * c_i * s_i
    Yp11 = y1_i * y1_i * c2 + y2_i * y2_i * s2
    Yp22 = y1_i * y1_i * s2 + y2_i * y2_i * c2
    Yp12 = (y1_i * y1_i - y2_i * y2_i) * c_i * s_i
    D11 = Fraction(1, 2) * (Fraction(1) - Yp11)
    D22 = (Fraction(1, 2) / z_i) * (z_i * z_i - Yp22)
    D12 = -(Fraction(1) / (Fraction(1) + z_i)) * Yp12
    M11, M22, M12 = Fraction(1) - Y11, z_i - Y22, -Y12
    trM, detM = M11 + M22, M11 * M22 - M12 * M12
    disc = (M11 - M22) ** 2 + Fraction(4) * M12 * M12
    trD = D11 + D22
    num_inf = (M11 - M22) * (D11 - D22) + Fraction(4) * M12 * D12
    assert trM > 0 and detM < 0 and trD < 0 and trD * trD * disc > num_inf * num_inf
    ex_qinf = certify_inbetweenness_violation_arb(z_i, y1_i, y2_i, c_i, s_i, Fraction(2), "inf", Fraction(9999999, 10000000))
    print(f"  EXACT Q PASS (q=inf, p=2): trD < 0, trD^2*disc > num^2, Arb excess > {ex_qinf.lower()}")

    # (d) Direct Arb in-betweenness violations for non-integer p > 1 and q in {1, 3/2, 3, inf}
    arb_cases = [
        (Fraction(5, 4), Fraction(1), Fraction(1, 10**8), Fraction(2), Fraction(1, 1000), Fraction(12, 13), Fraction(5, 13), Fraction(10**14 - 1, 10**14)),
        (Fraction(3, 2), Fraction(3, 2), Fraction(1, 10**8), Fraction(2), Fraction(1, 1000), Fraction(24, 25), Fraction(7, 25), Fraction(10**16 - 1, 10**16)),
        (Fraction(2), Fraction(3), Fraction(1, 10**5), Fraction(1, 2), Fraction(1, 1000), Fraction(24, 25), Fraction(7, 25), Fraction(10**14 - 1, 10**14)),
        (Fraction(5, 4), "inf", Fraction(1, 10**12), Fraction(1, 2), Fraction(1, 1000), Fraction(12, 13), Fraction(5, 13), Fraction(10**20 - 1, 10**20)),
    ]
    for p_q, q_tag, z_q, y1_q, y2_q, c_q, s_q, t_q in arb_cases:
        ex = certify_inbetweenness_violation_arb(z_q, y1_q, y2_q, c_q, s_q, p_q, q_tag, t_q)
        print(f"  ARB PASS (q={q_tag}, p={p_q}): ||Y-M_p(t)||_q - ||Y-X||_q > {ex.lower()}")


def h_p_arb(y: flint.arb, p: flint.arb) -> flint.arb:
    one = flint.arb(1)
    two = flint.arb(2)
    e1 = (one - p) / two
    e2 = (one + p) / two
    return arb_pow(y, e1) + arb_pow(y, -e1) - two * p * arb_pow(y, e2)


def psi_deriv_factor_arb(y: flint.arb, p: flint.arb) -> flint.arb:
    """Sign-determining factor (1-p)*(y^(-p) - y^(-1)) - 2*p*(1+p) of h_p'(y)."""
    one = flint.arb(1)
    two = flint.arb(2)
    return (one - p) * (arb_pow(y, -p) - one / y) - two * p * (one + p)


def certify_theorem4():
    print("[3/5] Certifying Theorem 4 (Exact Euclidean critical exponent p_* and p < p_* refutation)...")
    p_lo_q = Fraction(18023710934283062873, 10**20)
    p_hi_q = Fraction(18023710934283062874, 10**20)
    p_lo = q_to_arb(p_lo_q)
    p_hi = q_to_arb(p_hi_q)
    one = flint.arb(1)
    two = flint.arb(2)

    # Lower bound: p_* > p_lo via explicit witness (y0, alpha0) with Q(alpha0, y0; p_lo) < 0
    y0_q = Fraction(2533925273246700398, 10**17)
    a0_q = Fraction(1856377095522251188, 10**19)
    assert y0_q > Fraction(1) and Fraction(0) < a0_q < Fraction(1)
    y0 = q_to_arb(y0_q)
    a0 = q_to_arb(a0_q)
    assert a0 * y0 > one  # ensures dQ/dp > 0 strictly
    Q_lo = (one - a0 * y0) * (one - a0 * arb_pow(y0, p_lo)) + two * p_lo * a0 * (one - a0) * arb_pow(y0, p_lo + one)
    assert Q_lo < 0, f"Expected Q(a0, y0; p_lo) < 0, got {Q_lo}"

    # Upper bound: p_* < p_hi via analytic uniqueness of the single local maximum y_hi on (y_peak, inf)
    y_peak = arb_pow(one / p_hi, one / (one - p_hi))
    # Bisect the unique root y_hi of psi_deriv_factor_arb(y, p_hi) = 0 on [25, 26] in pure Fraction
    yl_q = Fraction(25)
    yr_q = Fraction(26)
    assert q_to_arb(yl_q) > y_peak
    assert psi_deriv_factor_arb(q_to_arb(yl_q), p_hi) > 0
    assert psi_deriv_factor_arb(q_to_arb(yr_q), p_hi) < 0
    for _ in range(95):
        ym_q = (yl_q + yr_q) / Fraction(2)
        val_m = psi_deriv_factor_arb(q_to_arb(ym_q), p_hi)
        if val_m > 0:
            yl_q = ym_q
        else:
            assert val_m < 0
            yr_q = ym_q
    y_hi_l = q_to_arb(yl_q)
    y_hi_r = q_to_arb(yr_q)
    assert y_hi_l > y_peak
    assert psi_deriv_factor_arb(y_hi_l, p_hi) > 0
    assert psi_deriv_factor_arb(y_hi_r, p_hi) < 0
    y_box = y_hi_l.union(y_hi_r)
    assert y_box.lower() <= y_hi_l and y_box.upper() >= y_hi_r
    margin_hi = h_p_arb(y_box, p_hi) - two * (one - two * p_hi).sqrt()
    assert margin_hi < 0, f"Expected h_{{p_hi}}(y_hi) < 2*sqrt(1-2*p_hi), got {margin_hi}"

    # Rigorous tail cutoff Y_max = 14000 where 2*p_hi*y^(p_hi+1) > 2*y > y + y^(p_hi)
    Y_max = flint.arb(14000)
    assert p_hi * arb_pow(Y_max, p_hi) > one

    r_lo = one / p_hi
    r_hi = one / p_lo
    print(f"  ARB PASS p_* in ({p_lo_q}, {p_hi_q}) [width 1e-20], Q_lo < {Q_lo.upper()}, margin_hi < {margin_hi.upper()}")
    print(f"  ARB PASS r_* = 1/p_* in ({r_lo.lower()}, {r_hi.upper()})")

    # Exact Q witness for q = 2, p = 1/6 < p_* (r = 6)
    a6, b1_6, b2_6, c6, s6 = Fraction(1, 100), Fraction(9, 5), Fraction(1, 100), Fraction(5, 13), Fraction(12, 13)
    g_1_6 = exact_g_q2_inv_int_r(a6, b1_6, b2_6, c6, s6, 6)
    assert g_1_6 < 0
    ex_1_6 = certify_inbetweenness_violation_arb(
        a6 ** 6, b1_6 ** 6, b2_6 ** 6, c6, s6, Fraction(1, 6), Fraction(2), Fraction(9999, 10000)
    )
    print(f"  EXACT Q PASS (q=2, p=1/6): g < 0, Arb excess > {ex_1_6.lower()}")

    # Exact Q witness for q = 2, p = -1 (harmonic mean)
    zm1, y1m1, y2m1, cm1, sm1 = Fraction(1, 10), Fraction(10), Fraction(1, 100), Fraction(3, 5), Fraction(4, 5)
    g_m1 = exact_g_q2_int_p(zm1, y1m1, y2m1, cm1, sm1, -1)
    assert g_m1 < 0
    ex_m1 = certify_inbetweenness_violation_arb(
        zm1, y1m1, y2m1, cm1, sm1, Fraction(-1), Fraction(2), Fraction(99999, 100000)
    )
    print(f"  EXACT Q PASS (q=2, p=-1): g = {g_m1} < 0, Arb excess > {ex_m1.lower()}")

    # Arb direct in-betweenness violation for p = 0 (log-Euclidean geometric mean) across q in {1, 2, 4, inf}
    for q_tag in [Fraction(1), Fraction(2), Fraction(4), "inf"]:
        ex0 = certify_inbetweenness_violation_arb(
            Fraction(1, 10**10), Fraction(10), Fraction(1, 10**60), Fraction(12, 13), Fraction(5, 13),
            Fraction(0), q_tag, Fraction(9999, 10000)
        )
        print(f"  ARB PASS (p=0 log-Euclidean, q={q_tag}): ||Y-M_0(t)||_q - ||Y-X||_q > {ex0.lower()}")


def certify_theorem5():
    print("[4/5] Certifying Theorem 5 (p = 1/2 universal UIN identity + operator-norm p_op)...")
    pop_lo_q = Fraction(27710791881685220446, 10**20)
    pop_hi_q = Fraction(27710791881685220447, 10**20)
    one, two = flint.arb(1), flint.arb(2)

    def phi_op(p: flint.arb) -> flint.arb:
        return (one - p) * ((one - p) / p).log() - two.log()

    assert phi_op(q_to_arb(pop_lo_q)) > 0
    assert phi_op(q_to_arb(pop_hi_q)) < 0
    print(f"  ARB PASS p_op in ({pop_lo_q}, {pop_hi_q}) [width 1e-20]")

    # Exact Q witness for q = inf, p = 1/4 < p_op (r = 4)
    a4, b1_4, b2_4 = Fraction(1, 100), Fraction(4, 3), Fraction(1, 100)
    c4, s4 = Fraction(20, 101), Fraction(99, 101)
    assert c4 * c4 + s4 * s4 == Fraction(1)
    c2, s2 = c4 * c4, s4 * s4
    z1, z2 = Fraction(1), a4 ** 4
    y1, y2 = b1_4 ** 4, b2_4 ** 4
    Y11, Y22, Y12 = y1 * c2 + y2 * s2, y1 * s2 + y2 * c2, (y1 - y2) * c4 * s4
    B11, B22, B12 = b1_4 * c2 + b2_4 * s2, b1_4 * s2 + b2_4 * c2, (b1_4 - b2_4) * c4 * s4
    L11, L22, L12 = Fraction(4), Fraction(4) * (a4 ** 3), (Fraction(1) - a4 ** 4) / (Fraction(1) - a4)
    D11, D22, D12 = L11 * (Fraction(1) - B11), L22 * (a4 - B22), -L12 * B12
    M11, M22, M12 = z1 - Y11, z2 - Y22, -Y12
    trM, detM = M11 + M22, M11 * M22 - M12 * M12
    disc = (M11 - M22) ** 2 + Fraction(4) * M12 * M12
    trD = D11 + D22
    num = (M11 - M22) * (D11 - D22) + Fraction(4) * M12 * D12
    assert trM < 0 and detM < 0 and trD > 0 and trD * trD * disc > num * num
    ex_op = certify_inbetweenness_violation_arb(z2, y1, y2, c4, s4, Fraction(1, 4), "inf", Fraction(99999, 100000))
    print(f"  EXACT Q PASS (q=inf, p=1/4): trD > 0, trD^2*disc > num^2, Arb excess > {ex_op.lower()}")

    # Exact Q verification of the p = 1/2 algebraic identity and SOS identity on 2x2 rational matrices
    A = ((Fraction(3), Fraction(1)), (Fraction(1), Fraction(2)))
    B = ((Fraction(5), Fraction(-2)), (Fraction(-2), Fraction(4)))
    t = Fraction(2, 7)

    def mm(X, Y):
        return (
            (X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]),
            (X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]),
        )

    def madd(X, Y, s1=Fraction(1), s2=Fraction(1)):
        return (
            (s1 * X[0][0] + s2 * Y[0][0], s1 * X[0][1] + s2 * Y[0][1]),
            (s1 * X[1][0] + s2 * Y[1][0], s1 * X[1][1] + s2 * Y[1][1]),
        )

    def tr(X):
        return X[0][0] + X[1][1]

    C = madd(A, B, t, Fraction(1) - t)
    A2, B2, C2 = mm(A, A), mm(B, B), mm(C, C)
    H = madd(A, B, Fraction(1), Fraction(-1))
    H2 = mm(H, H)
    lhs = madd(C2, B2, Fraction(1), Fraction(-1))
    rhs = madd(madd(A2, B2, Fraction(1), Fraction(-1)), H2, t, -t * (Fraction(1) - t))
    assert lhs == rhs, "p=1/2 algebraic identity failed!"
    g_half = Fraction(2) * tr(mm(mm(A, madd(A2, B2, Fraction(1), Fraction(-1))), H))
    sos_half = Fraction(2) * tr(mm(A2, H2)) + Fraction(2) * tr(mm(mm(A, H), mm(B, H)))
    assert g_half == sos_half and g_half > 0
    print(f"  EXACT Q PASS (p=1/2 identities): algebraic identity & SOS g_1/2 = {g_half} > 0")


def main() -> int:
    self_path = Path(__file__).resolve()
    ast_tuple = check_ast_zero_float(self_path)
    print(f"[0/5] Self AST audit on {self_path.name}: {ast_tuple}")
    assert ast_tuple == (0, 0, 0), f"AST zero-float gate failed: {ast_tuple}"

    certify_theorem2()
    certify_theorem3()
    certify_theorem4()
    certify_theorem5()

    print("[5/5] ALL_PASS (AST=(0,0,0), all exact-Q and FLINT-Arb certificates verified)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
