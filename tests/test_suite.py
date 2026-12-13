"""Layer 3 pytest test suite (run with `pytest -W error`) including adversarial negative controls."""

from fractions import Fraction
from pathlib import Path
import sys
import tempfile
import flint
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))
import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_self():
    assert vzf.check_ast_zero_float(REPO_ROOT / "verify" / "verify_zero_float.py") == (0, 0, 0)


def test_ast_negative_controls():
    """Adversarial negative controls: AST gate MUST catch float literal, float() call, and banned import."""
    with tempfile.TemporaryDirectory() as tmp:
        p1 = Path(tmp) / "bad_lit.py"
        p1.write_text("x = 0.5\n", encoding="utf-8")
        assert vzf.check_ast_zero_float(p1) == (1, 0, 0)

        p2 = Path(tmp) / "bad_call.py"
        p2.write_text("x = float(1)\n", encoding="utf-8")
        assert vzf.check_ast_zero_float(p2) == (0, 1, 0)

        p3 = Path(tmp) / "bad_import.py"
        p3.write_text("import numpy as np\n", encoding="utf-8")
        assert vzf.check_ast_zero_float(p3) == (0, 0, 1)


def test_theorem2_exact_q_and_negative_control():
    # Positive refutation witnesses for p > 2
    g3 = vzf.exact_g_q2_int_p(Fraction(1, 8), Fraction(1), Fraction(1, 1000), Fraction(99, 101), Fraction(20, 101), 3)
    assert g3 < 0
    g4 = vzf.exact_g_q2_int_p(Fraction(1, 4), Fraction(1), Fraction(1, 1000), Fraction(12, 13), Fraction(5, 13), 4)
    assert g4 < 0
    g6 = vzf.exact_g_q2_int_p(Fraction(1, 4), Fraction(1), Fraction(1, 1000), Fraction(15, 17), Fraction(8, 17), 6)
    assert g6 < 0
    g52 = vzf.exact_g_q2_halfint_5_2(Fraction(1, 10), Fraction(1, 1000), Fraction(899, 901), Fraction(60, 901))
    assert g52 < 0

    # Adversarial negative control: at p = 2 (Audenaert boundary) the EXACT SAME matrices MUST give g >= 0!
    g2_at_w3 = vzf.exact_g_q2_int_p(Fraction(1, 8), Fraction(1), Fraction(1, 1000), Fraction(99, 101), Fraction(20, 101), 2)
    g2_at_w4 = vzf.exact_g_q2_int_p(Fraction(1, 4), Fraction(1), Fraction(1, 1000), Fraction(12, 13), Fraction(5, 13), 2)
    assert g2_at_w3 > 0 and g2_at_w4 > 0

    # Adversarial negative control: commuting matrices (s = 0, c = 1) ALWAYS give g >= 0 even for p = 6!
    g6_comm = vzf.exact_g_q2_int_p(Fraction(1, 4), Fraction(1), Fraction(1, 1000), Fraction(1), Fraction(0), 6)
    assert g6_comm >= 0


def test_theorem3_rigidity_and_negative_control():
    # Direct Arb violation for q = 1, 3/2, 3, 4, inf at p > 1
    ex1 = vzf.certify_inbetweenness_violation_arb(
        Fraction(1, 100), Fraction(2), Fraction(1, 100), Fraction(12, 13), Fraction(5, 13),
        Fraction(2), Fraction(1), Fraction(999999, 1000000)
    )
    assert ex1 > 0

    # Adversarial negative control: at q = 2, p = 2 MUST NOT violate in-betweenness!
    with pytest.raises(AssertionError):
        vzf.certify_inbetweenness_violation_arb(
            Fraction(1, 100), Fraction(2), Fraction(1, 100), Fraction(12, 13), Fraction(5, 13),
            Fraction(2), Fraction(2), Fraction(999999, 1000000)
        )

    # Adversarial negative control: at p = 1 (arithmetic mean), EVERY q MUST NOT violate in-betweenness!
    for q_tag in [Fraction(1), Fraction(2), Fraction(4), "inf"]:
        with pytest.raises(AssertionError):
            vzf.certify_inbetweenness_violation_arb(
                Fraction(1, 100), Fraction(2), Fraction(1, 100), Fraction(12, 13), Fraction(5, 13),
                Fraction(1), q_tag, Fraction(999999, 1000000)
            )


def test_theorem4_p_star_bracket_and_adversarial_flip():
    # Verify p_lo gives Q < 0 and p_hi gives max_y h_{p_hi}(y) < 2*sqrt(1 - 2*p_hi)
    vzf.certify_theorem4()

    # Adversarial negative control: swapping p_lo and p_hi flips the sign of h_p(y_hi) - 2*sqrt(1 - 2*p)!
    p_lo = vzf.q_to_arb(Fraction(18023710934283062873, 10**20))
    y_star_approx = vzf.q_to_arb(Fraction(2533925273246700398, 10**17))
    margin_lo = vzf.h_p_arb(y_star_approx, p_lo) - flint.arb(2) * (flint.arb(1) - flint.arb(2) * p_lo).sqrt()
    assert margin_lo > 0

    # Adversarial negative control: at r = 5 (p = 1/5 > p_*), the exact rank-1 witness MUST be > 0!
    g_1_5 = vzf.exact_g_q2_inv_int_r(Fraction(1, 100), Fraction(9, 5), Fraction(1, 100), Fraction(5, 13), Fraction(12, 13), 5)
    assert g_1_5 > 0


def test_theorem5_p_op_and_half_identity():
    vzf.certify_theorem5()

    # Adversarial negative control: at p = 1/2, q = inf MUST NOT violate in-betweenness!
    with pytest.raises(AssertionError):
        vzf.certify_inbetweenness_violation_arb(
            Fraction(1, 100), Fraction(16, 9), Fraction(1, 100), Fraction(20, 101), Fraction(99, 101),
            Fraction(1, 2), "inf", Fraction(999, 1000)
        )


def test_full_layer1_main():
    assert vzf.main() == 0
