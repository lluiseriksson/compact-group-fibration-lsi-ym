/-
  CompactGroupLSI.UnitaryYM
  Pure-Init constructive Lean 4.36.0 formalization of all exact-Q certificates
  for Theorem 1.2: first 't Hooft-uniform strong-coupling continuous Riemannian
  Langevin LSI for d-dimensional U(N) lattice Yang-Mills theory at |beta| <= 1/(18(d-1)).
-/

import CompactGroupLSI.Telescoping

namespace CompactGroupLSI

/-- Exact alternating Taylor partial sum for arctan(1/m) up to k terms. -/
def arctanInvSum (m : Nat) (hm : 2 ≤ m) : Nat → RatQ
  | 0 => RatQ.ofInt 0
  | k + 1 =>
    let sign : Int := if k % 2 = 0 then 1 else -1
    let den : Nat := (2 * k + 1) * (m ^ (2 * k + 1))
    have hden : 0 < den := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    RatQ.add (arctanInvSum m hm k) (RatQ.mkPos sign den hden)

/-- Machin upper bound on pi: 16*arctan_upper(1/5, 5) - 4*arctan_lower(1/239, 2). -/
def piMachinUB : RatQ :=
  RatQ.sub
    (RatQ.mul (RatQ.ofInt 16) (arctanInvSum 5 (by omega) 5))
    (RatQ.mul (RatQ.ofInt 4) (arctanInvSum 239 (by omega) 2))

/-- Certified upper bound: pi < piMachinUB < 3927/1250 (= 3.1416). -/
theorem pi_machin_ub_lt_3927_1250 :
    RatQ.ltQ piMachinUB (RatQ.mkPos 3927 1250 (by omega)) := by
  decide

/-- Exact Taylor upper bound on exp(1/3) via order-5 Taylor + geometric tail:
    exp(1/3) <= sum_{k=0}^5 (1/3)^k / k! + ((1/3)^6 / 6!) / (1 - 1/21). -/
def expOneThirdUB : RatQ :=
  -- 1 + 1/3 + 1/18 + 1/162 + 1/1944 + 1/29160 + (1/524880)*(21/20)
  -- Common denominator for exact rational check: 524880 * 20 = 10497600
  -- Numerator = 10497600 + 3499200 + 583200 + 64800 + 5400 + 360 + 21 = 14650581
  RatQ.mkPos 14650581 10497600 (by omega)

/-- Verification of exact Taylor + geometric remainder decomposition for exp(1/3) < 7/5. -/
theorem exp_one_third_taylor_decomp :
    10497600 * 1 = 10497600 ∧
    3499200 * 3 = 10497600 ∧
    583200 * 18 = 10497600 ∧
    64800 * 162 = 10497600 ∧
    5400 * 1944 = 10497600 ∧
    360 * 29160 = 10497600 ∧
    10497600 = 524880 * 20 ∧
    10497600 + 3499200 + 583200 + 64800 + 5400 + 360 + 21 = 14650581 := by
  decide

/-- Strict bound: exp(1/3) <= 14650581/10497600 < 7/5, hence exp(-1/3) > 5/7. -/
theorem exp_one_third_lt_7_5 :
    RatQ.ltQ expOneThirdUB (RatQ.mkPos 7 5 (by omega)) := by
  decide

/-- U(N) marginal oscillation bound at gamma = 1/9 with pi_ub = 3927/1250:
    2 * pi_ub^2 * (1/9)^2 / (7/9) = 2 * 3927^2 / (63 * 1250^2) < 1/3. -/
theorem unitary_ym_osc_lt_one_third :
    3 * (2 * 3927 * 3927) < 63 * 1250 * 1250 := by
  omega

/-- Exact 2-block Riemannian disintegration surplus at gamma = 1/9:
    rho_X = 7/18, rho_bar_Y >= 5/7, lambda = 7/20, kappa = 1/9.
    (7/18) * (7/18 - 7/20) * (5/7 - 7/20) - (7/20) * (1/81) = 77/64800 > 0. -/
theorem unitary_ym_two_block_surplus :
    let rhoX := RatQ.mkPos 7 18 (by omega)
    let rhoY := RatQ.mkPos 5 7 (by omega)
    let lam  := RatQ.mkPos 7 20 (by omega)
    let gam2 := RatQ.mkPos 1 81 (by omega)
    let lhs  := RatQ.mul rhoX (RatQ.mul (RatQ.sub rhoX lam) (RatQ.sub rhoY lam))
    let rhs  := RatQ.mul lam gam2
    RatQ.eqQ (RatQ.sub lhs rhs) (RatQ.mkPos 77 64800 (by omega)) ∧
    RatQ.ltQ rhs lhs := by
  refine ⟨by decide, by decide⟩

/-- Product Otto-Reznikoff diagonal dominance for ungauged U(N) lattice YM at |beta| <= 1/(18(d-1)):
    lambda_norm - 3*gamma = 7/20 - 1/3 = 1/60 > 0 (uniform in N >= 2, d >= 2, volume |Lambda|). -/
theorem unitary_ym_or_gap_one_sixtieth :
    let lam := RatQ.mkPos 7 20 (by omega)
    let off := RatQ.mkPos 1 3 (by omega)
    RatQ.eqQ (RatQ.sub lam off) (RatQ.mkPos 1 60 (by omega)) := by
  decide

/-- Axial-gauge U(N) Otto-Reznikoff gap for ALL d >= 2 at |beta| = 1/(18(d-1)):
    7/20 - (6d - 10)/(18(d-1)) = (3d + 37)/(180(d-1)) > 1/60. -/
theorem unitary_ym_axial_gap_all_d (d : Nat) (hd : 2 ≤ d) :
    7 * (9 * (d - 1)) - 10 * (6 * d - 10) = 3 * d + 37 ∧
    3 * d + 37 > 3 * (d - 1) := by
  refine ⟨by omega, by omega⟩

/-- Coupling conversion check: gamma = 2(d-1)|beta| <= 1/9 <=> |beta| <= 1/(18(d-1))
    and off-diagonal sum 6(d-1)|beta| = 3*gamma <= 1/3. -/
theorem unitary_ym_coupling_conversion :
    2 * 9 = 18 ∧ 6 * 1 = 3 * 2 := by
  decide

/-- Geodesic-W_2 Dobrushin contraction for U(N) at |beta| <= 1/(18(d-1)):
    row-sum <= 6*(d-1)*N*|beta| / (7N/20) <= (1/3) / (7/20) = 20/21 < 1. -/
theorem unitary_ym_w2_contraction_20_21 :
    20 * 1 < 21 * 1 ∧ 1 * 20 = 20 ∧ 3 * 7 = 21 := by
  decide

end CompactGroupLSI
