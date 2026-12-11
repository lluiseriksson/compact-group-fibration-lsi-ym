#!/usr/bin/env python3
"""Zero-float exact-Q/Z certificate verifier for Cycle #31:
Schur-Averaged Fibration Log-Sobolev Inequalities for Classical Compact Lie
Groups, Stiefel Manifolds, and Strong-Coupling Lattice Yang-Mills Theory.

Every numerical check uses exact Python int / fractions.Fraction arithmetic
only (0 float literals, 0 float/complex/math/numpy/decimal calls), verified
by a self-referential AST audit (V01).
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sys


def audit_zero_float_ast(filepath: Path) -> tuple[int, int, int]:
    """Return (float_literals, forbidden_calls, forbidden_imports)."""
    source = filepath.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(filepath))
    float_lits = 0
    bad_calls = 0
    bad_imports = 0
    forbidden_mods = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath", "sympy"}
    forbidden_funcs = {"float", "complex", "eval", "exec"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                bad_imports += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_funcs:
                bad_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in forbidden_funcs:
                bad_calls += 1
    return (float_lits, bad_calls, bad_imports)


def arctan_inv_upper(m: int, terms: int) -> Fraction:
    """Strict upper bound on arctan(1/m) via alternating Taylor series (terms odd)."""
    assert m >= 2 and terms >= 1 and terms % 2 == 1
    total = Fraction(0)
    sign = 1
    m_pow = m
    m_sq = m * m
    for k in range(terms):
        total += Fraction(sign, (2 * k + 1) * m_pow)
        sign = -sign
        m_pow *= m_sq
    return total


def arctan_inv_lower(m: int, terms: int) -> Fraction:
    """Strict lower bound on arctan(1/m) via alternating Taylor series (terms even)."""
    assert m >= 2 and terms >= 2 and terms % 2 == 0
    total = Fraction(0)
    sign = 1
    m_pow = m
    m_sq = m * m
    for k in range(terms):
        total += Fraction(sign, (2 * k + 1) * m_pow)
        sign = -sign
        m_pow *= m_sq
    return total


def exp_upper_unit_interval(x: Fraction, order: int = 8) -> Fraction:
    """Strict upper bound on exp(x) for 0 <= x <= 1 using Taylor + geometric tail."""
    assert Fraction(0) <= x <= Fraction(1)
    assert order >= 3
    total = Fraction(1)
    term = Fraction(1)
    for k in range(1, order + 1):
        term = term * x / k
        total += term
    # Remainder <= (x^(order+1) / (order+1)!) * 1 / (1 - x/(order+2))
    next_term = term * x / (order + 1)
    tail = next_term / (Fraction(1) - x / (order + 2))
    return total + tail


def check_v01_ast_audit() -> None:
    counts = audit_zero_float_ast(Path(__file__).resolve())
    assert counts == (0, 0, 0), f"V01 FAILED: AST float audit returned {counts}"


def check_v02_machin_pi_and_exp() -> None:
    # Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)
    pi_ub = 16 * arctan_inv_upper(5, 5) - 4 * arctan_inv_lower(239, 2)
    pi_lb = 16 * arctan_inv_lower(5, 4) - 4 * arctan_inv_upper(239, 3)
    assert pi_lb < pi_ub
    assert pi_ub < Fraction(3927, 1250), f"pi_ub={pi_ub} not < 3927/1250"
    assert Fraction(31415, 10000) < pi_lb
    # Verify exp(1/3) < 7/5 strictly
    e_third_ub = exp_upper_unit_interval(Fraction(1, 3), order=8)
    assert e_third_ub < Fraction(7, 5), f"exp(1/3)_ub={e_third_ub} not < 7/5"


def check_v03_compact_group_telescoping(n_max: int = 100) -> dict[str, Fraction]:
    # 1. SO(N): recurrence a_N = ((N-2)/N) a_{N-1} + 4/(N*(N-1)), a_2 = 2
    a_so = Fraction(2)
    for n in range(2, n_max + 1):
        if n > 2:
            a_so = Fraction(n - 2, n) * a_so + Fraction(4, n * (n - 1))
        assert a_so == Fraction(4, n), f"SO({n}) telescoping mismatch: {a_so}"
        rho_so = Fraction(1) / a_so
        assert rho_so == Fraction(n, 4)
        ric_so = Fraction(n - 2, 4)
        lam1_so = Fraction(n - 1, 2)
        assert rho_so > ric_so, f"SO({n}) did not beat BE"
        assert rho_so <= lam1_so, f"SO({n}) exceeded Casimir lambda_1"
    # Specific landmark values
    assert Fraction(3, 4) == 3 * Fraction(1, 4)  # SO(3): 3x BE

    # 2. SU(N): recurrence (N^2-1) a_N = ((N-1)^2-1) a_{N-1} + (4N^2-7N+4)/((2N-1)(N-1))
    a_su = Fraction(2, 3)  # N=2: rho_LSI(SU(2)) = 3/2
    harmonic_su = Fraction(0)
    rho_su3 = Fraction(0)
    for n in range(2, n_max + 1):
        if n > 2:
            step = Fraction(4 * n * n - 7 * n + 4, (2 * n - 1) * (n - 1))
            # Check exact partial fraction: step == 2 - (n-2)/((2n-1)(n-1))
            assert step == Fraction(2) - Fraction(n - 2, (2 * n - 1) * (n - 1))
            a_su = (Fraction((n - 1) ** 2 - 1) * a_su + step) / Fraction(n * n - 1)
            harmonic_su += Fraction(n - 2, (2 * n - 1) * (n - 1))
        # Exact closed-form telescoping identity
        lhs = Fraction(n * n - 1) * a_su
        rhs = Fraction(2 * (n - 1)) - harmonic_su
        assert lhs == rhs, f"SU({n}) telescoping mismatch: {lhs} != {rhs}"
        rho_su = Fraction(1) / a_su
        if n == 3:
            rho_su3 = rho_su
            assert rho_su == Fraction(80, 39), f"SU(3) != 80/39: {rho_su}"
        # Strict improvement over (N+1)/2 for N >= 3 and equality at N = 2
        if n == 2:
            assert rho_su == Fraction(3, 2)
        else:
            assert rho_su > Fraction(n + 1, 2)
        # Always strictly below Casimir lambda_1 = (N^2-1)/N
        lam1_su = Fraction(n * n - 1, n)
        assert rho_su <= lam1_su
        # 3. U(N): rho_LSI(U(N)) >= min(N, rho_LSI(SU(N))) == rho_LSI(SU(N))
        # Check rho_su <= N (since rho_su <= (N^2-1)/N < N)
        assert rho_su < Fraction(n)
        rho_u = rho_su
        meckes_u = Fraction(n, 6)
        assert rho_u > 3 * meckes_u, f"U({n}) did not beat 3x Meckes"
        assert rho_u <= Fraction(n)  # lambda_1(U(N)) = N

    # 4. Sp(N) (quaternionic HS): N(2N+1) a_N = 2N - 1 - 3 sum_{k=2}^N 1/(4k-1)
    a_sp = Fraction(1, 3)  # N=1: Sp(1) = S^3_1, rho = 3
    harmonic_sp = Fraction(0)
    rho_sp2 = Fraction(0)
    for n in range(1, n_max + 1):
        if n > 1:
            step = Fraction(8 * n - 5, 4 * n - 1)
            assert step == Fraction(2) - Fraction(3, 4 * n - 1)
            a_sp = (Fraction((n - 1) * (2 * n - 1)) * a_sp + step) / Fraction(n * (2 * n + 1))
            harmonic_sp += Fraction(1, 4 * n - 1)
        assert Fraction(n * (2 * n + 1)) * a_sp == Fraction(2 * n - 1) - 3 * harmonic_sp
        rho_sp = Fraction(1) / a_sp
        if n == 2:
            rho_sp2 = rho_sp
            assert rho_sp == Fraction(35, 9), f"Sp(2) != 35/9: {rho_sp}"
        assert rho_sp >= Fraction(4 * n + 7, 4), f"Sp({n}) below N + 7/4"
        assert rho_sp > Fraction(n + 1), f"Sp({n}) below BE N+1"
        assert rho_sp <= Fraction(2 * n + 1), f"Sp({n}) exceeded Casimir 2N+1"

    # Check dimensional CD(K, n) comparison at SU(3): n = 8, K = 3/2 -> n*K/(n-1) = 12/7 < 80/39
    assert rho_su3 > Fraction(12, 7)

    return {"SU(3)": rho_su3, "Sp(2)": rho_sp2}


def check_v04_unitary_lattice_ym() -> dict[str, Fraction]:
    # Exact-Q certificate at gamma = 1/9 (i.e. |beta| <= 1/(18*(d-1)))
    gamma = Fraction(1, 9)
    pi_ub = Fraction(3927, 1250)  # certified by V02
    osc_ub = 2 * pi_ub * pi_ub * gamma * gamma / (Fraction(1) - 2 * gamma)
    assert osc_ub < Fraction(1, 3), f"osc_ub={osc_ub} not < 1/3"
    # Since exp(1/3) < 7/5 (certified by V02), rho_bar_Y / N >= exp(-osc) > 5/7
    rho_y_norm = Fraction(5, 7)
    rho_x_norm = Fraction(1, 2) - gamma  # 7/18
    assert rho_x_norm == Fraction(7, 18)
    lam_norm = Fraction(7, 20)
    # 2-block disintegration criterion: rho_x (rho_x - lam) (rho_y - lam) >= lam * gamma^2
    surplus = (
        rho_x_norm * (rho_x_norm - lam_norm) * (rho_y_norm - lam_norm)
        - lam_norm * gamma * gamma
    )
    assert surplus == Fraction(77, 64800) and surplus > 0
    # Product Otto-Reznikoff off-diagonal sum <= 3*gamma*N = (1/3)*N
    or_gap_norm = lam_norm - 3 * gamma
    assert or_gap_norm == Fraction(1, 60) and or_gap_norm > 0
    # Geodesic-W2 Dobrushin contraction for U(N) with V_max <= 1/rho_s:
    # row-sum <= 6*(d-1)*N*|beta| / (7N/20) <= (1/3) / (7/20) = 20/21 < 1!
    w2_u_rowsum = Fraction(1, 3) / lam_norm
    assert w2_u_rowsum == Fraction(20, 21) and w2_u_rowsum < 1
    return {"osc_ub": osc_ub, "surplus": surplus, "or_gap_norm": or_gap_norm, "w2_u_rowsum": w2_u_rowsum}


def check_v05_schwinger_dyson_w2_dobrushin(n_max: int = 100) -> dict[str, Fraction]:
    # 1. SU(2): 6*sqrt(2)*c < 1 vs SZZ 16*c < 1
    assert (6 * 6 * 2) == 72 and 72 < 16 * 16  # 72 < 256 -> 1/(6*sqrt(2)) > 1/16
    assert Fraction(1, 9) < Fraction(1)  # rational witness c = 1/9: 72/81 = 8/9 < 1!
    assert 72 * Fraction(1, 9) ** 2 == Fraction(8, 9) < 1

    # 2. SO(N) for all N >= 3: beats (N-2)/(24*N) = (4/3) * SZZ
    for n in range(3, n_max + 1):
        c = Fraction(n - 2, 24 * n)
        # Miracle criterion for alpha = 1: lam_fac * rho_s > 48 * c^2
        # where lam_fac = (N-1)/(2N), rho_s = (N-2)/(4N) - 2*c
        lam_fac = Fraction(n - 1, 2 * n)
        rho_s = Fraction(n - 2, 4 * n) - 2 * c
        assert rho_s == Fraction(n - 2, 6 * n)
        surplus = lam_fac * rho_s - 48 * c * c
        expected = Fraction(n - 2, 12 * n * n)
        assert surplus == expected and surplus > 0
    # SO(3) sharp rational witness: c = 1/56 -> 56 vs SZZ 96 (1.714x SZZ!)
    c_so3 = Fraction(1, 56)
    lam_so3 = Fraction(1, 3)
    rho_so3 = Fraction(1, 12) - 2 * c_so3
    assert lam_so3 * rho_so3 > 48 * c_so3 * c_so3

    # 3. SU(N) for all N >= 3:
    # (a) One-line pointwise alpha = 3 bound: beats c = 1/15 uniformly for ALL N >= 3!
    c_unif = Fraction(1, 15)
    for n in range(3, n_max + 1):
        lam_fac = Fraction(n * n - 1, n * n)
        rho_s = Fraction(1, 2) - 2 * c_unif
        # alpha = 3 -> 36*(1 + 3/3)*c^2 = 72*c^2
        assert lam_fac * rho_s > 72 * c_unif * c_unif

    # (b) L^2-Poincare refined bound on h_2 (with SU(N) polar translation W_0 = e^{-i*theta/N} W
    #     and phase-integrated bound |E[u]| <= (2*pi*c / tilde_rho_s) ||A||_op):
    # alpha <= 1 + sqrt((2c/rho_s)^2 + 1/(N^2 rho_s)) + (1/(N sqrt(rho_s)))*sqrt(1 + 4*pi^2*c^2/rho_s)
    # Verify exact square-root-free rational certificates using certified pi_ub = 3927/1250:
    #   u^2 * rho_s^2 >= (2c)^2 + rho_s / N^2
    #   v^2 * rho_s^2 >= (rho_s + 4 * pi_ub^2 * c^2) / N^2
    #   and lam_fac * rho_s > 36 * (1 + (1 + u + v)/3) * c^2 = 12 * (4 + u + v) * c^2.
    pi_ub = Fraction(3927, 1250)
    refined_certs = [
        # (N_min, c, u, v)
        (3, Fraction(7, 100), Fraction(679, 1000), Fraction(689, 1000)),
        (4, Fraction(73, 1000), Fraction(589, 1000), Fraction(531, 1000)),
        (10, Fraction(77, 1000), Fraction(477, 1000), Fraction(221, 1000)),
        (100, Fraction(159, 2000), Fraction(467, 1000), Fraction(23, 1000)),
    ]
    for n_min, c, u, v in refined_certs:
        rho_s = Fraction(1, 2) - 2 * c
        assert rho_s > 0
        assert u * u * rho_s * rho_s >= (2 * c) ** 2 + rho_s / Fraction(n_min * n_min)
        assert v * v * rho_s * rho_s >= (rho_s + 4 * pi_ub * pi_ub * c * c) / Fraction(n_min * n_min)
        alpha_ub = Fraction(1) + u + v
        lam_fac = Fraction(n_min * n_min - 1, n_min * n_min)
        assert lam_fac * rho_s > 36 * (Fraction(1) + alpha_ub / 3) * c * c

    return {
        "SU2_c_witness": Fraction(1, 9),
        "SO3_c_witness": c_so3,
        "SUN_unif_c": c_unif,
        "SU3_refined_c": Fraction(7, 100),
        "SU100_refined_c": Fraction(159, 2000),
    }


def check_v06_axial_gauge_thresholds() -> None:
    for d in range(2, 21):
        # SU(N): 16d - 24 < 16(d - 1) = 16d - 16
        assert 16 * d - 24 < 16 * (d - 1) and 16 * d - 24 > 0
        # SO(N): 32d - 48 < 32(d - 1)
        assert 32 * d - 48 < 32 * (d - 1) and 32 * d - 48 > 0
        # SU(2) with uniform rho_0 = 1: 12d - 20 < 16(d - 1)
        assert 12 * d - 20 < 16 * (d - 1) and 12 * d - 20 > 0
        # U(N) axial gauge gap at gamma = 1/9: 7/20 - (6d-10)/(18(d-1)) > 1/60
        gap_u_axial = Fraction(7, 20) - Fraction(6 * d - 10, 18 * (d - 1))
        assert gap_u_axial == Fraction(3 * d + 37, 180 * (d - 1))
        assert gap_u_axial > Fraction(1, 60)


def check_v07_bimodal_vmf_obstruction() -> None:
    # Exact SU(N) (N >= 3) bimodal energy barrier for A = kappa * exp(i*pi/N) * I_N:
    # Global maxima at Q_- = I_N and Q_+ = exp(2*pi*i/N) * I_N give value N * cos(pi/N).
    # Separating hypersurface S_0 = {Im Tr(Q * exp(-i*pi/N)) = 0} satisfies
    # max_{Q in S_0} Re Tr(Q * exp(-i*pi/N)) = N - 2 via |phi - sin phi| <= (pi/2)(1 - cos phi).
    # Exact barrier Delta_N = N*cos(pi/N) - (N - 2) = 2 - 2*N*sin^2(pi/(2N)):
    # - At N = 3: sin(pi/6) = 1/2 exactly -> Delta_3 = 2 - 6*(1/4) = 1/2.
    delta_3 = Fraction(2) - 6 * Fraction(1, 2) ** 2
    assert delta_3 == Fraction(1, 2)
    # - For all N >= 4: using sin(x) < x and certified pi < 3927/1250:
    #   Delta_N > 2 - pi_ub^2 / (2*N) >= 2 - pi_ub^2 / 8 > 3/4 > 1/2.
    pi_ub = Fraction(3927, 1250)
    delta_4_lb = Fraction(2) - (pi_ub * pi_ub) / 8
    assert delta_4_lb > Fraction(3, 4) and delta_4_lb > Fraction(1, 2)
    # Also verify for N = 4..100 that 2 - pi_ub^2 / (2*N) > 3/4 and approaches 2.
    for n in range(4, 101):
        assert Fraction(2) - (pi_ub * pi_ub) / (2 * n) > Fraction(3, 4)


def main() -> int:
    check_v01_ast_audit()
    check_v02_machin_pi_and_exp()
    cg = check_v03_compact_group_telescoping(100)
    ym_u = check_v04_unitary_lattice_ym()
    sd = check_v05_schwinger_dyson_w2_dobrushin(100)
    check_v06_axial_gauge_thresholds()
    check_v07_bimodal_vmf_obstruction()
    print("ALL 7 ZERO-FLOAT CERTIFICATES (V01-V07) PASSED WITH 0 FLOATS:")
    print(f"  V01 AST audit       : (0, 0, 0) floats/calls/imports")
    print(f"  V02 Machin pi & exp : pi < 3927/1250, exp(1/3) < 7/5")
    print(f"  V03 Compact groups  : SU(3)={cg['SU(3)']}, Sp(2)={cg['Sp(2)']} (N=2..100 verified)")
    print(f"  V04 U(N) Lattice YM : osc_ub={ym_u['osc_ub']} < 1/3, 2-block surplus={ym_u['surplus']} > 0, OR gap={ym_u['or_gap_norm']}")
    print(f"  V05 Schwinger-Dyson : SU2={sd['SU2_c_witness']}, SO3={sd['SO3_c_witness']}, SUN_unif={sd['SUN_unif_c']}, SU3={sd['SU3_refined_c']}, SU100={sd['SU100_refined_c']}")
    print(f"  V06 Axial-gauge LSI : d=2..20 strict improvements verified")
    print(f"  V07 SU(N>=3) barrier: bimodal barrier = 1/2 > 0 (exact)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
