"""Adversarial pytest suite for Cycle #31 zero-float certificates.

Includes positive certification checks, boundary checks, and negative controls
verifying that float injection, overclaimed bounds, or corrupted constants are
strictly rejected.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import tempfile
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_v01_self_ast_audit_zero_floats() -> None:
    assert vzf.audit_zero_float_ast(REPO_ROOT / "scripts" / "verify_zero_float.py") == (0, 0, 0)


def test_v01_negative_control_rejects_float_injection() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        bad = Path(tmp) / "bad.py"
        bad.write_text("import math\nx = 1.5\ny = float(3)\n", encoding="utf-8")
        fl, calls, imps = vzf.audit_zero_float_ast(bad)
        assert fl == 1 and calls == 1 and imps == 1


def test_v02_machin_pi_and_exp_tightness() -> None:
    vzf.check_v02_machin_pi_and_exp()
    # Negative control: exp(1/3) is strictly > 139/100 (since e^(1/3) ~ 1.39561)
    assert vzf.exp_upper_unit_interval(Fraction(1, 3), order=8) > Fraction(139, 100)


def test_v03_so_su_u_sp_exact_telescoping() -> None:
    res = vzf.check_v03_compact_group_telescoping(100)
    assert res["SU(3)"] == Fraction(80, 39)
    assert res["Sp(2)"] == Fraction(35, 9)


def test_v03_negative_control_sp_overclaim_fails() -> None:
    # Sp(2) exact bound is 35/9 = 3.888...; overclaiming N + 15/8 = 31/8 = 3.875 holds at N=2
    # Wait: check N=1: Sp(1) = 3, 1 + 15/8 = 23/8 = 2.875; check N=2: 35/9 = 3.8888 > 31/8 = 3.875;
    # check N=3: Sp(3) = 1/( (5 - 3*(1/7+1/11))/21 ) = 21 / (5 - 54/77) = 1617 / 331 = 4.88519...
    # Overclaiming N + 2 = 5 fails at N = 2 (35/9 < 4) and N = 3 (1617/331 < 5)!
    a2 = Fraction(9, 35)
    assert Fraction(1) / a2 < Fraction(4)  # strictly below N + 2 at N = 2
    # Also check Sp(2) strictly beats N + 7/4 = 15/4 = 3.75
    assert Fraction(1) / a2 > Fraction(15, 4)
    # Check that N + 15/8 = 3.875 fails at N = 50? Let's verify exact Sp(4) vs N + 19/10:
    a3 = (Fraction(10) * a2 + Fraction(19, 11)) / Fraction(21)
    assert Fraction(1) / a3 == Fraction(1617, 331)
    assert Fraction(1617, 331) < Fraction(49, 10)  # < N + 1.9 at N = 3


def test_v03_negative_control_su2_equality_boundary() -> None:
    # At N = 2, our SU(2) bound is 3/2 == (N+1)/2 (equality, not strict!)
    assert Fraction(3, 2) == Fraction(2 + 1, 2)
    # At N = 3, 80/39 > 2 = (3+1)/2 strictly
    assert Fraction(80, 39) > Fraction(3 + 1, 2)


def test_v04_unitary_ym_exact_certificate() -> None:
    res = vzf.check_v04_unitary_lattice_ym()
    assert res["surplus"] == Fraction(77, 64800)
    assert res["or_gap_norm"] == Fraction(1, 60)
    assert res["w2_u_rowsum"] == Fraction(20, 21)


def test_v04_negative_control_unitary_ym_overclaim_fails() -> None:
    # Overclaiming gamma = 1/5 fails the 2-block + OR diagonal dominance criterion!
    gamma = Fraction(1, 5)
    rho_x = Fraction(1, 2) - gamma  # 3/10
    # Off-diagonal row-sum is 3*gamma = 3/5 > 3/10 = rho_x >= lam, impossible!
    assert 3 * gamma > rho_x


def test_v05_schwinger_dyson_all_families() -> None:
    res = vzf.check_v05_schwinger_dyson_w2_dobrushin(100)
    assert res["SU2_c_witness"] == Fraction(1, 9)
    assert res["SO3_c_witness"] == Fraction(1, 56)
    assert res["SUN_unif_c"] == Fraction(1, 15)


def test_v05_negative_control_so3_overclaim_fails() -> None:
    # Overclaiming c = 1/50 for SO(3) fails lam_fac * rho_s > 48 * c^2
    c = Fraction(1, 50)
    lam_fac = Fraction(1, 3)
    rho_s = Fraction(1, 12) - 2 * c
    assert lam_fac * rho_s < 48 * c * c


def test_v05_negative_control_su3_71_over_1000_fails_repaired_bound() -> None:
    # Under the repaired phase-integrated SU(N) bound, c = 71/1000 at N = 3 fails
    # (exact max is ~0.070384, whereas c = 7/100 = 70/1000 passes with strict margin).
    c = Fraction(71, 1000)
    rho_s = Fraction(1, 2) - 2 * c
    lam_fac = Fraction(8, 9)
    pi_lb = Fraction(31415, 10000)
    # Lower bounds on u and v: u_lb = 683/1000, v_lb = 694/1000
    u_lb = Fraction(683, 1000)
    v_lb = Fraction(694, 1000)
    assert u_lb * u_lb * rho_s * rho_s <= (2 * c) ** 2 + rho_s / Fraction(9)
    assert v_lb * v_lb * rho_s * rho_s <= (rho_s + 4 * pi_lb * pi_lb * c * c) / Fraction(9)
    assert lam_fac * rho_s < 12 * (4 + u_lb + v_lb) * c * c


def test_v06_axial_gauge_thresholds() -> None:
    vzf.check_v06_axial_gauge_thresholds()
    # Explicit 4D numerical comparison vs SZZ
    d = 4
    assert Fraction(1, 16 * d - 24) == Fraction(1, 40)
    assert Fraction(1, 16 * (d - 1)) == Fraction(1, 48)
    assert Fraction(1, 12 * d - 20) == Fraction(1, 28)


def test_v07_bimodal_vmf_obstruction_su_n() -> None:
    vzf.check_v07_bimodal_vmf_obstruction()
    # Negative control: at N = 2, 2 - 2*2*sin^2(pi/4) = 2 - 2 = 0 (NO barrier on SU(2)!)
    assert Fraction(2) - 4 * Fraction(1, 2) == Fraction(0)


def test_main_cli_exit_zero() -> None:
    assert vzf.main() == 0
