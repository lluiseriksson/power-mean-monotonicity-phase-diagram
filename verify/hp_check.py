#!/usr/bin/env python3
"""Layer 2 independent high-precision verifier (50 decimal digits via mpmath).

Independently cross-checks all constants, asymptotics, counterexamples,
and positive-region monotonicity claims without importing Layer 1.
"""

import sys
import mpmath as mp

mp.mp.dps = 120


def sym2_eigh_mp(a11, a12, a22):
    tr = a11 + a22
    diff = a11 - a22
    sdisc = mp.sqrt(diff * diff + 4 * a12 * a12)
    l1 = (tr + sdisc) / 2
    l2 = (tr - sdisc) / 2
    p11 = (a11 - l2) / sdisc
    p22 = (a22 - l2) / sdisc
    p12 = a12 / sdisc
    return l1, l2, (p11, p12, p22), (1 - p11, -p12, 1 - p22)


def sym2_pow_mp(a11, a12, a22, r):
    l1, l2, P1, P2 = sym2_eigh_mp(a11, a12, a22)
    assert l1 > 0 and l2 > 0
    l1r, l2r = l1 ** r, l2 ** r
    return (
        l1r * P1[0] + l2r * P2[0],
        l1r * P1[1] + l2r * P2[1],
        l1r * P1[2] + l2r * P2[2],
    )


def sym2_exp_mp(a11, a12, a22):
    l1, l2, P1, P2 = sym2_eigh_mp(a11, a12, a22)
    e1, e2 = mp.exp(l1), mp.exp(l2)
    return (
        e1 * P1[0] + e2 * P2[0],
        e1 * P1[1] + e2 * P2[1],
        e1 * P1[2] + e2 * P2[2],
    )


def schatten_norm_mp(m11, m12, m22, q):
    l1, l2, _, _ = sym2_eigh_mp(m11, m12, m22)
    s1, s2 = abs(l1), abs(l2)
    if q == "inf":
        return max(s1, s2)
    return (s1 ** q + s2 ** q) ** (mp.mpf(1) / q)


def check_constants():
    # 1. p_*, y_*, alpha_*, r_* to 50 digits
    def F1(p, y):
        return y ** ((1 - p) / 2) + y ** (-(1 - p) / 2) - 2 * p * y ** ((1 + p) / 2) - 2 * mp.sqrt(1 - 2 * p)

    def F2(p, y):
        return (1 - p) * (y ** (-p) - 1 / y) - 2 * p * (1 + p)

    p_star, y_star = mp.findroot(lambda p, y: (F1(p, y), F2(p, y)), (mp.mpf("0.180237"), mp.mpf("25.339")))
    r_star = 1 / p_star
    alpha_star = (y_star + y_star ** p_star - 2 * p_star * y_star ** (p_star + 1)) / (
        2 * (1 - 2 * p_star) * y_star ** (p_star + 1)
    )
    assert abs(F1(p_star, y_star)) < mp.mpf("1e-48")
    assert abs(F2(p_star, y_star)) < mp.mpf("1e-48")
    assert mp.mpf("0.18023710934283062873") < p_star < mp.mpf("0.18023710934283062874")
    assert mp.mpf("5.5482469933419260229") < r_star < mp.mpf("5.5482469933419260231")

    # 2. p_op solving ((1-p)/p)^(1-p) = 2 to 50 digits
    p_op = mp.findroot(lambda p: (1 - p) * mp.log((1 - p) / p) - mp.log(2), mp.mpf("0.2771"))
    assert abs(((1 - p_op) / p_op) ** (1 - p_op) - 2) < mp.mpf("1e-48")
    assert mp.mpf("0.27710791881685220446") < p_op < mp.mpf("0.27710791881685220447")
    print(f"  p_*  = {mp.nstr(p_star, 40)}")
    print(f"  r_*  = {mp.nstr(r_star, 40)}")
    print(f"  y_*  = {mp.nstr(y_star, 40)}")
    print(f"  a_*  = {mp.nstr(alpha_star, 40)}")
    print(f"  p_op = {mp.nstr(p_op, 40)}")


def check_asymptotic_theorem2():
    # Verify exact printed identity (eq. thm2-exact) AND leading asymptotic for p > 2
    for p_str in ["2.1", "2.5", "3.0", "4.0"]:
        p = mp.mpf(p_str)
        for z_str in ["0.1", "1e-18"]:
            z = mp.mpf(z_str)
            s2 = z / 2
            c2 = 1 - s2
            g = (s2 * s2) / p + (z - s2) * (z ** p - s2) * (z ** (1 - p)) / p + 2 * (1 - z) / (1 - z ** p) * c2 * s2
            g_exact = -(z ** (3 - p)) / (4 * p) + z * (((1 - z) / (1 - z ** p)) * (1 - z / 2) + 3 * z / (4 * p))
            assert abs(g - g_exact) < mp.mpf("1e-100"), f"Exact identity mismatch at p={p_str}, z={z_str}"
        z = mp.mpf("1e-18")
        s2 = z / 2
        c2 = 1 - s2
        g = (s2 * s2) / p + (z - s2) * (z ** p - s2) * (z ** (1 - p)) / p + 2 * (1 - z) / (1 - z ** p) * c2 * s2
        pred = -(z ** (3 - p)) / (4 * p) + z
        ratio = g / pred
        assert abs(ratio - 1) < mp.mpf("1e-12"), f"Asymptotic mismatch at p={p_str}: ratio={ratio}"
    print("  Theorem 2 exact identity and asymptotic check PASS (p in {2.1, 2.5, 3.0, 4.0})")


def check_direct_monotonicity_failures():
    # Direct evaluation of t -> ||Y - M_p(t; X, Y)||_q showing strict non-monotonicity and in-betweenness failure
    def check_case(name, z, y1, y2, c, s, p, q, t):
        c2, s2, cs = c * c, s * s, c * s
        Y11, Y22, Y12 = y1 * c2 + y2 * s2, y1 * s2 + y2 * c2, (y1 - y2) * cs
        if p == 0:
            lY11 = mp.log(y1) * c2 + mp.log(y2) * s2
            lY22 = mp.log(y1) * s2 + mp.log(y2) * c2
            lY12 = (mp.log(y1) - mp.log(y2)) * cs
            lX11 = (0 - (1 - t) * lY11) / t
            lX22 = (mp.log(z) - (1 - t) * lY22) / t
            lX12 = (-(1 - t) * lY12) / t
            X11, X12, X22 = sym2_exp_mp(lX11, lX12, lX22)
        else:
            zp, yp1, yp2 = z ** p, y1 ** p, y2 ** p
            Yp11, Yp22, Yp12 = yp1 * c2 + yp2 * s2, yp1 * s2 + yp2 * c2, (yp1 - yp2) * cs
            Xp11 = (1 - (1 - t) * Yp11) / t
            Xp22 = (zp - (1 - t) * Yp22) / t
            Xp12 = (-(1 - t) * Yp12) / t
            X11, X12, X22 = sym2_pow_mp(Xp11, Xp12, Xp22, 1 / p)
        d_t = schatten_norm_mp(Y11 - 1, Y12, Y22 - z, q)
        d_1 = schatten_norm_mp(Y11 - X11, Y12 - X12, Y22 - X22, q)
        assert d_t > d_1, f"Failed {name}: d(t)={d_t} <= d(1)={d_1}"

    check_case("Thm2 p=3 q=2", mp.mpf(1)/8, mp.mpf(1), mp.mpf("1e-3"), mp.mpf(99)/101, mp.mpf(20)/101, mp.mpf(3), mp.mpf(2), mp.mpf("0.999"))
    check_case("Thm2 p=2.05 q=2", mp.mpf("1e-30"), mp.mpf(1), mp.mpf("1e-50"), mp.sqrt(1 - mp.mpf("5e-31")), mp.sqrt(mp.mpf("5e-31")), mp.mpf("2.05"), mp.mpf(2), mp.mpf(1) - mp.mpf("1e-68"))
    check_case("Thm3 q=1 p=2", mp.mpf("1e-2"), mp.mpf(2), mp.mpf("1e-2"), mp.mpf(12)/13, mp.mpf(5)/13, mp.mpf(2), mp.mpf(1), mp.mpf("0.999999"))
    check_case("Thm3 q=4 p=2", mp.mpf(1)/500, mp.mpf("0.5"), mp.mpf("1e-3"), mp.mpf(12)/13, mp.mpf(5)/13, mp.mpf(2), mp.mpf(4), mp.mpf("0.9999999"))
    check_case("Thm3 q=inf p=2", mp.mpf(1)/500, mp.mpf("0.5"), mp.mpf("1e-3"), mp.mpf(12)/13, mp.mpf(5)/13, mp.mpf(2), "inf", mp.mpf("0.9999999"))
    check_case("Thm4 q=2 p=1/6", mp.mpf("1e-12"), (mp.mpf(9)/5)**6, mp.mpf("1e-12"), mp.mpf(5)/13, mp.mpf(12)/13, mp.mpf(1)/6, mp.mpf(2), mp.mpf("0.9999"))
    check_case("Thm4 q=2 p=-1", mp.mpf("0.1"), mp.mpf(10), mp.mpf("0.01"), mp.mpf(3)/5, mp.mpf(4)/5, mp.mpf(-1), mp.mpf(2), mp.mpf("0.99999"))
    check_case("Thm4 q=1 p=0", mp.mpf("1e-10"), mp.mpf(10), mp.mpf("1e-60"), mp.mpf(12)/13, mp.mpf(5)/13, mp.mpf(0), mp.mpf(1), mp.mpf("0.9999"))
    check_case("Thm5 q=inf p=1/4", mp.mpf("1e-8"), (mp.mpf(4)/3)**4, mp.mpf("1e-8"), mp.mpf(20)/101, mp.mpf(99)/101, mp.mpf(1)/4, "inf", mp.mpf("0.99999"))
    print("  Direct 50-digit monotonicity/in-betweenness failure checks PASS (9/9)")


def check_positive_regimes():
    # Stress-check positive regimes:
    # (a) p = 1/2 contraction bound ||Y - M_{1/2}(s)||_q <= (1 - (1 - s/t)^2) ||Y - M_{1/2}(t)||_q across q in {1, 2, 4, inf}
    X11, X12, X22 = mp.mpf(5), mp.mpf(2), mp.mpf(3)
    Y11, Y12, Y22 = mp.mpf(2), mp.mpf(-1), mp.mpf(7)
    Ax11, Ax12, Ax22 = sym2_pow_mp(X11, X12, X22, mp.mpf("0.5"))
    Ay11, Ay12, Ay22 = sym2_pow_mp(Y11, Y12, Y22, mp.mpf("0.5"))
    for s_val, t_val in [(mp.mpf("0.2"), mp.mpf("0.8")), (mp.mpf("0.5"), mp.mpf("1.0"))]:
        Cs11, Cs12, Cs22 = s_val * Ax11 + (1 - s_val) * Ay11, s_val * Ax12 + (1 - s_val) * Ay12, s_val * Ax22 + (1 - s_val) * Ay22
        Ct11, Ct12, Ct22 = t_val * Ax11 + (1 - t_val) * Ay11, t_val * Ax12 + (1 - t_val) * Ay12, t_val * Ax22 + (1 - t_val) * Ay22
        Ms11, Ms12, Ms22 = sym2_pow_mp(Cs11, Cs12, Cs22, mp.mpf(2))
        Mt11, Mt12, Mt22 = sym2_pow_mp(Ct11, Ct12, Ct22, mp.mpf(2))
        lam = s_val / t_val
        factor = 1 - (1 - lam) ** 2
        for q in [mp.mpf(1), mp.mpf(2), mp.mpf(4), "inf"]:
            ds = schatten_norm_mp(Y11 - Ms11, Y12 - Ms12, Y22 - Ms22, q)
            dt = schatten_norm_mp(Y11 - Mt11, Y12 - Mt12, Y22 - Mt22, q)
            assert ds <= factor * dt + mp.mpf("1e-48"), f"Contraction failed for q={q}"
    # (b) q = 2 monotonicity for p in {0.181, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0}
    for p_str in ["0.181", "0.25", "0.5", "0.75", "1.0", "1.5", "2.0"]:
        p = mp.mpf(p_str)
        Xp11, Xp12, Xp22 = sym2_pow_mp(X11, X12, X22, p)
        Yp11, Yp12, Yp22 = sym2_pow_mp(Y11, Y12, Y22, p)
        prev = mp.mpf(0)
        for k in range(1, 11):
            tk = mp.mpf(k) / 10
            M11, M12, M22 = sym2_pow_mp(tk * Xp11 + (1 - tk) * Yp11, tk * Xp12 + (1 - tk) * Yp12, tk * Xp22 + (1 - tk) * Yp22, 1 / p)
            cur = schatten_norm_mp(Y11 - M11, Y12 - M12, Y22 - M22, mp.mpf(2))
            assert cur >= prev - mp.mpf("1e-48")
            prev = cur
    print("  Positive regime 50-digit checks PASS")


def main() -> int:
    print("Running 50-digit mpmath independent verification...")
    check_constants()
    check_asymptotic_theorem2()
    check_direct_monotonicity_failures()
    check_positive_regimes()
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
