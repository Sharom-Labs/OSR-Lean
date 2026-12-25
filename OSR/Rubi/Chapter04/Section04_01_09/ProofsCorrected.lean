module

public import OSR.Rubi.Chapter04.Section04_01_09.StatedCorrected
public import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.1.9: corrected substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.conditions rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.body
        [(.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.conditions (undefinedAtZerosOf rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.body
        [(.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]) rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.result rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.integrals rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM (L.restrictedIntegrandHasValueAndPowers_away_from_zeros _ _ _) _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected] at hc hF ⊢
    have := L.fn.sq ((env "d") + (env "e") * x)
    grind
  · have hF := hN.self_of_nhds
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at hz
    slope_values [rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
    casesm* _ ∧ _
    obtain rfl : n2 = 2 * n := by assumption
    obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
    obtain ⟨j1, hj1⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = (2 * ↑j1) := by linear_combination 2 * hj1
    obtain ⟨j2, hj2⟩ : ∃ j : ℤ, p = ↑j := by assumption
    obtain rfl : p = (↑j2) := by linear_combination hj2
    have x0 := L.pow.ne_zero _ _ hz
    have q0 := L.fn.sq (d + e * x)
    have s0 := x0
    have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
    have h1 : P.powDefined (I.sin (d + e * x)) ((2 * ↑j0)) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have k0 : P.pow (I.sin (d + e * x)) ((2 * ↑j0)) = (I.sin (d + e * x)) ^ ((2 * j0) : ℤ) := by
      rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h2 : P.powDefined (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ((↑j2)) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have k1 : P.pow (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ((↑j2)) = (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ (j2 : ℤ) := by
      rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h3 : P.powDefined (I.sin (d + e * x)) ((2 * ↑j1)) := by assumption
    have n3 := L.pow.ne_zero _ _ h3
    have k2 : P.pow (I.sin (d + e * x)) ((2 * ↑j1)) = (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) := by
      rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h4 : P.powDefined (I.sin (d + e * x)) (2 * (2 * ↑j1)) := by assumption
    have n4 := L.pow.ne_zero _ _ h4
    have k3 : P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1)) = (I.sin (d + e * x)) ^ ((4 * j1) : ℤ) := by
      rw [show (2 * (2 * ↑j1) : 𝕜) = (((4 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have hb0 : 1 + I.ext.fn "f" [d, e] ^ 2 * (I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ 2 = 1 + I.fn .cot (d + e * x) ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have p0 : ¬e = 0 := by first | assumption | grind
    have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x4 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1)) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x4; grind) | grind)
    have N0 : I.sin (d + e * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x0
    have y0_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K0 : (I.sin (d + e * x)) ^ ((2 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_0])
    have b2 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x4; grind) | grind)
    have N2 : I.sin (d + e * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x0
    have y2_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K2 : (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b2) (by
        simp only [mul_zpow, one_zpow, y2_0])
    have b3 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x4; grind) | grind)
    have N3 : I.sin (d + e * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x0
    have y3_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((4 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K3 : (I.sin (d + e * x)) ^ ((4 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((4 * j1) : ℤ)) b3) (by
        simp only [mul_zpow, one_zpow, y3_0])
    have b5 : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x4; grind) | grind)
    have N5 : 1 + I.fn .cot (d + e * x) ^ 2 ≠ 0 := by rw [b5]; exact zpow_ne_zero _ x0
    have y5_0 : ((I.sin (d + e * x)) ^ (-2 : ℤ)) ^ (j1 : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K5 : (1 + I.fn .cot (d + e * x) ^ 2) ^ (j1 : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b5) (by
        simp only [mul_zpow, one_zpow, y5_0])
    have i5 : P.powDefined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) := by
      have := L.pow.int_defined (1 + I.fn .cot (d + e * x) ^ 2) (j1) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j1 : ℤ)) : 𝕜) = (2 * ↑j1) * 2⁻¹ by push_cast; ring] at this
    have fi5 := L.alg.ne_zero _ _ i5
    have k5 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) = (1 + I.fn .cot (d + e * x) ^ 2) ^ (j1 : ℤ) := by
      rw [show ((2 * ↑j1) * 2⁻¹ : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b6 : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x4; grind) | grind)
    have N6 : 1 + I.fn .cot (d + e * x) ^ 2 ≠ 0 := by rw [b6]; exact zpow_ne_zero _ x0
    have y6_0 : ((I.sin (d + e * x)) ^ (-2 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K6 : (1 + I.fn .cot (d + e * x) ^ 2) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (-4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b6) (by
        simp only [mul_zpow, one_zpow, y6_0])
    have i6 : P.powDefined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1)) := by
      have := L.pow.int_defined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * j1)) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((2 * j1) : ℤ)) : 𝕜) = (2 * ↑j1) by push_cast; ring] at this
    have fi6 := L.alg.ne_zero _ _ i6
    have k6 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1)) = (1 + I.fn .cot (d + e * x) ^ 2) ^ ((2 * j1) : ℤ) := by
      rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b7 : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x4; grind) | grind)
    have N7 : 1 + I.fn .cot (d + e * x) ^ 2 ≠ 0 := by rw [b7]; exact zpow_ne_zero _ x0
    have y7_0 : ((I.sin (d + e * x)) ^ (-2 : ℤ)) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) = (I.sin (d + e * x)) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K7 : (1 + I.fn .cot (d + e * x) ^ 2) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 + 2 * j1 * j2 + 1) : ℤ)) b7) (by
        simp only [mul_zpow, one_zpow, y7_0])
    have i7 : P.powDefined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1) := by
      have := L.pow.int_defined (1 + I.fn .cot (d + e * x) ^ 2) ((j0 + 2 * j1 * j2 + 1)) (by first | exact N7 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((j0 + 2 * j1 * j2 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1 by push_cast; ring] at this
    have fi7 := L.alg.ne_zero _ _ i7
    have k7 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1) = (1 + I.fn .cot (d + e * x) ^ 2) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) := by
      rw [show ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1 : 𝕜) = (((j0 + 2 * j1 * j2 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b1 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1)) = (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x4; grind) | grind)
    have N1 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1)) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x4
    have y1_4 : ((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have b4 : c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1) = (I.sin (d + e * x)) ^ ((-4 * j1) : ℤ) * (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ) := by
      have sp0 : (I.sin (d + e * x)) ^ ((-4 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-4 : ℤ) := by
        simp only [← zpow_mul, ← zpow_add₀ x0]
        first | done | (congr 1; ring)
      simp only [zpow_one, sp0, k0, k2, k3, k5, k6, k7]
      try simp only [K0, K2, K3, K5, K6, K7]
      have hZ00 := zpow_ne_zero j0 x0
      generalize (I.sin (d + e * x)) ^ j0 = Z00 at *
      have hZ01 := zpow_ne_zero j1 x0
      generalize (I.sin (d + e * x)) ^ j1 = Z01 at *
      have hZ02 := zpow_ne_zero (j1*j2) x0
      generalize (I.sin (d + e * x)) ^ (j1*j2) = Z02 at *
      have hZ40 := zpow_ne_zero j2 x4
      generalize (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ j2 = Z40 at *
      try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]
      field_simp
      first | done | ring1 | (clear * - q0 s0 p0; grind) | grind
    have N4 : c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1) ≠ 0 := by rw [b4]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x4)
    have y4_0 : ((I.sin (d + e * x)) ^ ((-4 * j1) : ℤ)) ^ (j2 : ℤ) = ((I.sin (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have y4_4 : ((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have K4 : (c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1)) ^ (j2 : ℤ) = (((I.sin (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ)) * (((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j2 : ℤ)) b4) (by
        simp only [mul_zpow, one_zpow, y4_0, y4_4])
    have i4 : P.powDefined (c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1)) ((↑j2)) := by
      have := L.pow.int_defined (c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1)) (j2) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j2 : ℤ)) : 𝕜) = (↑j2) by push_cast; ring] at this
    have fi4 := L.alg.ne_zero _ _ i4
    have k4 : P.pow (c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1)) ((↑j2)) = (c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1)) ^ (j2 : ℤ) := by
      rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try simp only [k1, k4]
       try simp only [K4]
       have hX3 := zpow_ne_zero j2 x4
       generalize (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ j2 = X3 at *
       try simp only [k0, k1, k2, k3, k4, k5, k6, k7]
       try simp only [K0, K2, K3, K4, K5, K6, K7]
       have hX0 := zpow_ne_zero j0 x0
       generalize (I.sin (d + e * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j1 x0
       generalize (I.sin (d + e * x)) ^ j1 = X1 at *
       have hX2 := zpow_ne_zero (j1*j2) x0
       generalize (I.sin (d + e * x)) ^ (j1*j2) = X2 at *
       generalize hB1 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1)) = B1 at *
       generalize hB0 : I.sin (d + e * x) = B0 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
       try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1
       field_simp
       try field_simp at hB0
       try field_simp at hB1
       first
         | done
         | ring1
         | (clear * - q0 hB0 hB1; grind)
         | grind
         | (clear * - q0 s0 p0 hB0 hB1 n1 n2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3, k4, k5, k6, k7]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))

theorem rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected .real :=
  (holdsForAllExponentsWithHeads_substitution_away_from_zeros ⟨rfl, rfl, rfl⟩ rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads]) rfl

theorem rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected .complex :=
  (holdsForAllExponentsWithHeads_substitution_away_from_zeros ⟨rfl, rfl, rfl⟩ rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule011SinPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads]) rfl

theorem rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.conditions rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.body
        [(.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.conditions (undefinedAtZerosOf rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.body
        [(.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]) rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.result rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.integrals rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM (L.restrictedIntegrandHasValueAndPowers_away_from_zeros _ _ _) _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected] at hc hF ⊢
    have := L.fn.sq ((env "d") + (env "e") * x)
    grind
  · have hF := hN.self_of_nhds
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at hz
    slope_values [rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
    casesm* _ ∧ _
    obtain rfl : n2 = 2 * n := by assumption
    obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
    obtain ⟨j1, hj1⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = (2 * ↑j1) := by linear_combination 2 * hj1
    obtain ⟨j2, hj2⟩ : ∃ j : ℤ, p = ↑j := by assumption
    obtain rfl : p = (↑j2) := by linear_combination hj2
    have x0 := L.pow.ne_zero _ _ hz
    have q0 := L.fn.sq (d + e * x)
    have c0 := x0
    have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
    have h1 : P.powDefined (I.cos (d + e * x)) ((2 * ↑j0)) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have k0 : P.pow (I.cos (d + e * x)) ((2 * ↑j0)) = (I.cos (d + e * x)) ^ ((2 * j0) : ℤ) := by
      rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h2 : P.powDefined (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ((↑j2)) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have k1 : P.pow (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ((↑j2)) = (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ (j2 : ℤ) := by
      rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h3 : P.powDefined (I.cos (d + e * x)) ((2 * ↑j1)) := by assumption
    have n3 := L.pow.ne_zero _ _ h3
    have k2 : P.pow (I.cos (d + e * x)) ((2 * ↑j1)) = (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) := by
      rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h4 : P.powDefined (I.cos (d + e * x)) (2 * (2 * ↑j1)) := by assumption
    have n4 := L.pow.ne_zero _ _ h4
    have k3 : P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1)) = (I.cos (d + e * x)) ^ ((4 * j1) : ℤ) := by
      rw [show (2 * (2 * ↑j1) : 𝕜) = (((4 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have hb0 : 1 + I.ext.fn "f" [d, e] ^ 2 * (I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ 2 = 1 + I.tan (d + e * x) ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have p0 : ¬e = 0 := by first | assumption | grind
    have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x4 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1)) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x1 x4; grind) | grind)
    have N0 : I.cos (d + e * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
    have y0_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K0 : (I.cos (d + e * x)) ^ ((2 * j0) : ℤ) = (((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_1])
    have b2 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x1 x4; grind) | grind)
    have N2 : I.cos (d + e * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x1
    have y2_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K2 : (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b2) (by
        simp only [mul_zpow, one_zpow, y2_1])
    have b3 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x1 x4; grind) | grind)
    have N3 : I.cos (d + e * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x1
    have y3_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((4 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K3 : (I.cos (d + e * x)) ^ ((4 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((4 * j1) : ℤ)) b3) (by
        simp only [mul_zpow, one_zpow, y3_1])
    have b5 : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x1 x4; grind) | grind)
    have N5 : 1 + I.tan (d + e * x) ^ 2 ≠ 0 := by rw [b5]; exact zpow_ne_zero _ x1
    have y5_1 : ((I.cos (d + e * x)) ^ (-2 : ℤ)) ^ (j1 : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K5 : (1 + I.tan (d + e * x) ^ 2) ^ (j1 : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b5) (by
        simp only [mul_zpow, one_zpow, y5_1])
    have i5 : P.powDefined (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) := by
      have := L.pow.int_defined (1 + I.tan (d + e * x) ^ 2) (j1) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j1 : ℤ)) : 𝕜) = (2 * ↑j1) * 2⁻¹ by push_cast; ring] at this
    have fi5 := L.alg.ne_zero _ _ i5
    have k5 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) = (1 + I.tan (d + e * x) ^ 2) ^ (j1 : ℤ) := by
      rw [show ((2 * ↑j1) * 2⁻¹ : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b6 : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x1 x4; grind) | grind)
    have N6 : 1 + I.tan (d + e * x) ^ 2 ≠ 0 := by rw [b6]; exact zpow_ne_zero _ x1
    have y6_1 : ((I.cos (d + e * x)) ^ (-2 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K6 : (1 + I.tan (d + e * x) ^ 2) ^ ((2 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (-4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b6) (by
        simp only [mul_zpow, one_zpow, y6_1])
    have i6 : P.powDefined (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1)) := by
      have := L.pow.int_defined (1 + I.tan (d + e * x) ^ 2) ((2 * j1)) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((2 * j1) : ℤ)) : 𝕜) = (2 * ↑j1) by push_cast; ring] at this
    have fi6 := L.alg.ne_zero _ _ i6
    have k6 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1)) = (1 + I.tan (d + e * x) ^ 2) ^ ((2 * j1) : ℤ) := by
      rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b7 : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x1 x4; grind) | grind)
    have N7 : 1 + I.tan (d + e * x) ^ 2 ≠ 0 := by rw [b7]; exact zpow_ne_zero _ x1
    have y7_1 : ((I.cos (d + e * x)) ^ (-2 : ℤ)) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) = (I.cos (d + e * x)) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K7 : (1 + I.tan (d + e * x) ^ 2) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) = ((I.cos (d + e * x)) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 + 2 * j1 * j2 + 1) : ℤ)) b7) (by
        simp only [mul_zpow, one_zpow, y7_1])
    have i7 : P.powDefined (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1) := by
      have := L.pow.int_defined (1 + I.tan (d + e * x) ^ 2) ((j0 + 2 * j1 * j2 + 1)) (by first | exact N7 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((j0 + 2 * j1 * j2 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1 by push_cast; ring] at this
    have fi7 := L.alg.ne_zero _ _ i7
    have k7 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1) = (1 + I.tan (d + e * x) ^ 2) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) := by
      rw [show ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1 : 𝕜) = (((j0 + 2 * j1 * j2 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b1 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1)) = (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x1 x4; grind) | grind)
    have N1 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1)) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x4
    have y1_4 : ((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have b4 : c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1) = (I.cos (d + e * x)) ^ ((-4 * j1) : ℤ) * (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ) := by
      have sp1 : (I.cos (d + e * x)) ^ ((-4 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-4 : ℤ) := by
        simp only [← zpow_mul, ← zpow_add₀ x1]
        first | done | (congr 1; ring)
      simp only [zpow_one, sp1, k0, k2, k3, k5, k6, k7]
      try simp only [K0, K2, K3, K5, K6, K7]
      have hZ10 := zpow_ne_zero j0 x1
      generalize (I.cos (d + e * x)) ^ j0 = Z10 at *
      have hZ11 := zpow_ne_zero j1 x1
      generalize (I.cos (d + e * x)) ^ j1 = Z11 at *
      have hZ12 := zpow_ne_zero (j1*j2) x1
      generalize (I.cos (d + e * x)) ^ (j1*j2) = Z12 at *
      have hZ40 := zpow_ne_zero j2 x4
      generalize (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ j2 = Z40 at *
      try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]
      field_simp
      first | done | ring1 | (clear * - q0 c0 p0; grind) | grind
    have N4 : c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1) ≠ 0 := by rw [b4]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x4)
    have y4_1 : ((I.cos (d + e * x)) ^ ((-4 * j1) : ℤ)) ^ (j2 : ℤ) = ((I.cos (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have y4_4 : ((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have K4 : (c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1)) ^ (j2 : ℤ) = (((I.cos (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ)) * (((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j2 : ℤ)) b4) (by
        simp only [mul_zpow, one_zpow, y4_1, y4_4])
    have i4 : P.powDefined (c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1)) ((↑j2)) := by
      have := L.pow.int_defined (c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1)) (j2) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j2 : ℤ)) : 𝕜) = (↑j2) by push_cast; ring] at this
    have fi4 := L.alg.ne_zero _ _ i4
    have k4 : P.pow (c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1)) ((↑j2)) = (c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1)) ^ (j2 : ℤ) := by
      rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try simp only [k1, k4]
       try simp only [K4]
       have hX3 := zpow_ne_zero j2 x4
       generalize (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ j2 = X3 at *
       try simp only [k0, k1, k2, k3, k4, k5, k6, k7]
       try simp only [K0, K2, K3, K4, K5, K6, K7]
       have hX0 := zpow_ne_zero j0 x1
       generalize (I.cos (d + e * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j1 x1
       generalize (I.cos (d + e * x)) ^ j1 = X1 at *
       have hX2 := zpow_ne_zero (j1*j2) x1
       generalize (I.cos (d + e * x)) ^ (j1*j2) = X2 at *
       generalize hB1 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1)) = B1 at *
       generalize hB0 : I.cos (d + e * x) = B0 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
       try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1
       field_simp
       try field_simp at hB0
       try field_simp at hB1
       first
         | done
         | ring1
         | (clear * - q0 hB0 hB1; grind)
         | grind
         | (clear * - q0 c0 p0 hB0 hB1 n1 n2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3, k4, k5, k6, k7]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))

theorem rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected .real :=
  (holdsForAllExponentsWithHeads_substitution_away_from_zeros ⟨rfl, rfl, rfl⟩ rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads]) rfl

theorem rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected .complex :=
  (holdsForAllExponentsWithHeads_substitution_away_from_zeros ⟨rfl, rfl, rfl⟩ rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule012CosPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads]) rfl

theorem rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.conditions rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.body
        [(.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.conditions (undefinedAtZerosOf rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.body
        [(.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]) rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.result rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.integrals rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM (L.restrictedIntegrandHasValueAndPowers_away_from_zeros _ _ _) _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected] at hc hF ⊢
    have := L.fn.sq ((env "d") + (env "e") * x)
    grind
  · have hF := hN.self_of_nhds
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at hz
    slope_values [rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
    casesm* _ ∧ _
    obtain rfl : n2 = 2 * n := by assumption
    obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
    obtain ⟨j1, hj1⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = (2 * ↑j1) := by linear_combination 2 * hj1
    obtain ⟨j2, hj2⟩ : ∃ j : ℤ, p = ↑j := by assumption
    obtain rfl : p = (↑j2) := by linear_combination hj2
    have x0 := L.pow.ne_zero _ _ hz
    have q0 := L.fn.sq (d + e * x)
    have s0 := x0
    have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
    have h1 : P.powDefined (I.cos (d + e * x)) ((2 * ↑j0)) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have k0 : P.pow (I.cos (d + e * x)) ((2 * ↑j0)) = (I.cos (d + e * x)) ^ ((2 * j0) : ℤ) := by
      rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h2 : P.powDefined (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ((↑j2)) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have k1 : P.pow (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ((↑j2)) = (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ (j2 : ℤ) := by
      rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h3 : P.powDefined (I.sin (d + e * x)) ((2 * ↑j1)) := by assumption
    have n3 := L.pow.ne_zero _ _ h3
    have k2 : P.pow (I.sin (d + e * x)) ((2 * ↑j1)) = (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) := by
      rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h4 : P.powDefined (I.sin (d + e * x)) (2 * (2 * ↑j1)) := by assumption
    have n4 := L.pow.ne_zero _ _ h4
    have k3 : P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1)) = (I.sin (d + e * x)) ^ ((4 * j1) : ℤ) := by
      rw [show (2 * (2 * ↑j1) : 𝕜) = (((4 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have hb0 : 1 + I.ext.fn "f" [d, e] ^ 2 * (I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ 2 = 1 + I.fn .cot (d + e * x) ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have p0 : ¬e = 0 := by first | assumption | grind
    have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x2 : I.ext.fn "f" [d, e] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x5 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1)) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x1 x2 x5; grind) | grind)
    have N0 : I.cos (d + e * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
    have y0_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K0 : (I.cos (d + e * x)) ^ ((2 * j0) : ℤ) = (((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_1])
    have b2 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x1 x2 x5; grind) | grind)
    have N2 : I.sin (d + e * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x0
    have y2_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K2 : (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b2) (by
        simp only [mul_zpow, one_zpow, y2_0])
    have b3 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x1 x2 x5; grind) | grind)
    have N3 : I.sin (d + e * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x0
    have y3_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((4 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K3 : (I.sin (d + e * x)) ^ ((4 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((4 * j1) : ℤ)) b3) (by
        simp only [mul_zpow, one_zpow, y3_0])
    have b4 : I.ext.fn "f" [d, e] = (I.ext.fn "f" [d, e]) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x1 x2 x5; grind) | grind)
    have N4 : I.ext.fn "f" [d, e] ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x2
    have y4_2 : ((I.ext.fn "f" [d, e]) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.ext.fn "f" [d, e]) ^ (1 : ℤ) * ((I.ext.fn "f" [d, e]) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x2]
      first | done | (congr 1; ring)
    have K4 : (I.ext.fn "f" [d, e]) ^ ((2 * j0 + 1) : ℤ) = ((I.ext.fn "f" [d, e]) ^ (1 : ℤ) * ((I.ext.fn "f" [d, e]) ^ j0) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b4) (by
        simp only [mul_zpow, one_zpow, y4_2])
    have i4 : P.powDefined (I.ext.fn "f" [d, e]) ((2 * ↑j0) + 1) := by
      have := L.pow.int_defined (I.ext.fn "f" [d, e]) ((2 * j0 + 1)) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((2 * j0 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) + 1 by push_cast; ring] at this
    have fi4 := L.alg.ne_zero _ _ i4
    have k4 : P.pow (I.ext.fn "f" [d, e]) ((2 * ↑j0) + 1) = (I.ext.fn "f" [d, e]) ^ ((2 * j0 + 1) : ℤ) := by
      rw [show ((2 * ↑j0) + 1 : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b7 : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x1 x2 x5; grind) | grind)
    have N7 : 1 + I.fn .cot (d + e * x) ^ 2 ≠ 0 := by rw [b7]; exact zpow_ne_zero _ x0
    have y7_0 : ((I.sin (d + e * x)) ^ (-2 : ℤ)) ^ (j1 : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K7 : (1 + I.fn .cot (d + e * x) ^ 2) ^ (j1 : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b7) (by
        simp only [mul_zpow, one_zpow, y7_0])
    have i7 : P.powDefined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) := by
      have := L.pow.int_defined (1 + I.fn .cot (d + e * x) ^ 2) (j1) (by first | exact N7 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j1 : ℤ)) : 𝕜) = (2 * ↑j1) * 2⁻¹ by push_cast; ring] at this
    have fi7 := L.alg.ne_zero _ _ i7
    have k7 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) = (1 + I.fn .cot (d + e * x) ^ 2) ^ (j1 : ℤ) := by
      rw [show ((2 * ↑j1) * 2⁻¹ : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b8 : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x1 x2 x5; grind) | grind)
    have N8 : 1 + I.fn .cot (d + e * x) ^ 2 ≠ 0 := by rw [b8]; exact zpow_ne_zero _ x0
    have y8_0 : ((I.sin (d + e * x)) ^ (-2 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K8 : (1 + I.fn .cot (d + e * x) ^ 2) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (-4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b8) (by
        simp only [mul_zpow, one_zpow, y8_0])
    have i8 : P.powDefined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1)) := by
      have := L.pow.int_defined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * j1)) (by first | exact N8 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((2 * j1) : ℤ)) : 𝕜) = (2 * ↑j1) by push_cast; ring] at this
    have fi8 := L.alg.ne_zero _ _ i8
    have k8 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1)) = (1 + I.fn .cot (d + e * x) ^ 2) ^ ((2 * j1) : ℤ) := by
      rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b9 : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x1 x2 x5; grind) | grind)
    have N9 : 1 + I.fn .cot (d + e * x) ^ 2 ≠ 0 := by rw [b9]; exact zpow_ne_zero _ x0
    have y9_0 : ((I.sin (d + e * x)) ^ (-2 : ℤ)) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) = (I.sin (d + e * x)) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K9 : (1 + I.fn .cot (d + e * x) ^ 2) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 + 2 * j1 * j2 + 1) : ℤ)) b9) (by
        simp only [mul_zpow, one_zpow, y9_0])
    have i9 : P.powDefined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1) := by
      have := L.pow.int_defined (1 + I.fn .cot (d + e * x) ^ 2) ((j0 + 2 * j1 * j2 + 1)) (by first | exact N9 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((j0 + 2 * j1 * j2 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1 by push_cast; ring] at this
    have fi9 := L.alg.ne_zero _ _ i9
    have k9 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1) = (1 + I.fn .cot (d + e * x) ^ 2) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) := by
      rw [show ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1 : 𝕜) = (((j0 + 2 * j1 * j2 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b5 : I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹ = (I.sin (d + e * x)) ^ (-1 : ℤ) * (I.cos (d + e * x)) ^ (1 : ℤ) * (I.ext.fn "f" [d, e]) ^ (-1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x1 x2 x5; grind) | grind)
    have N5 : I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹ ≠ 0 := by rw [b5]; exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)) (zpow_ne_zero _ x2)
    have y5_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have y5_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have y5_2 : ((I.ext.fn "f" [d, e]) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.ext.fn "f" [d, e]) ^ j0) ^ (-2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x2]
      first | done | (congr 1; ring)
    have K5 : (I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ ((2 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ)) * (((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) * (((I.ext.fn "f" [d, e]) ^ j0) ^ (-2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b5) (by
        simp only [mul_zpow, one_zpow, y5_0, y5_1, y5_2])
    have i5 : P.powDefined (I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * ↑j0)) := by
      have := L.pow.int_defined (I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * j0)) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((2 * j0) : ℤ)) : 𝕜) = (2 * ↑j0) by push_cast; ring] at this
    have fi5 := L.alg.ne_zero _ _ i5
    have k5 : P.pow (I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * ↑j0)) = (I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ ((2 * j0) : ℤ) := by
      rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b1 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1)) = (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 s0 p0 x0 x1 x2 x5; grind) | grind)
    have N1 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1)) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x5
    have y1_5 : ((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have b6 : c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1) = (I.sin (d + e * x)) ^ ((-4 * j1) : ℤ) * (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ) := by
      have sp0 : (I.sin (d + e * x)) ^ ((-4 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-4 : ℤ) := by
        simp only [← zpow_mul, ← zpow_add₀ x0]
        first | done | (congr 1; ring)
      simp only [zpow_one, sp0, k2, k3, k7, k8, k9]
      try simp only [K2, K3, K7, K8, K9]
      have hZ00 := zpow_ne_zero j1 x0
      generalize (I.sin (d + e * x)) ^ j1 = Z00 at *
      have hZ01 := zpow_ne_zero j0 x0
      generalize (I.sin (d + e * x)) ^ j0 = Z01 at *
      have hZ02 := zpow_ne_zero (j1*j2) x0
      generalize (I.sin (d + e * x)) ^ (j1*j2) = Z02 at *
      have hZ10 := zpow_ne_zero j0 x1
      generalize (I.cos (d + e * x)) ^ j0 = Z10 at *
      have hZ20 := zpow_ne_zero j0 x2
      generalize (I.ext.fn "f" [d, e]) ^ j0 = Z20 at *
      have hZ50 := zpow_ne_zero j2 x5
      generalize (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ j2 = Z50 at *
      try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]
      field_simp
      first | done | ring1 | (clear * - q0 s0 p0; grind) | grind
    have N6 : c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1) ≠ 0 := by rw [b6]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x5)
    have y6_0 : ((I.sin (d + e * x)) ^ ((-4 * j1) : ℤ)) ^ (j2 : ℤ) = ((I.sin (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have y6_5 : ((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have K6 : (c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1)) ^ (j2 : ℤ) = (((I.sin (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ)) * (((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j2 : ℤ)) b6) (by
        simp only [mul_zpow, one_zpow, y6_0, y6_5])
    have i6 : P.powDefined (c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1)) ((↑j2)) := by
      have := L.pow.int_defined (c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1)) (j2) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j2 : ℤ)) : 𝕜) = (↑j2) by push_cast; ring] at this
    have fi6 := L.alg.ne_zero _ _ i6
    have k6 : P.pow (c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1)) ((↑j2)) = (c + b * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) (2 * ↑j1)) ^ (j2 : ℤ) := by
      rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try simp only [k1, k6]
       try simp only [K6]
       have hX5 := zpow_ne_zero j2 x5
       generalize (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1))) ^ j2 = X5 at *
       try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]
       try simp only [K0, K2, K3, K4, K5, K6, K7, K8, K9]
       have hX0 := zpow_ne_zero j1 x0
       generalize (I.sin (d + e * x)) ^ j1 = X0 at *
       have hX1 := zpow_ne_zero j0 x0
       generalize (I.sin (d + e * x)) ^ j0 = X1 at *
       have hX2 := zpow_ne_zero (j1*j2) x0
       generalize (I.sin (d + e * x)) ^ (j1*j2) = X2 at *
       have hX3 := zpow_ne_zero j0 x1
       generalize (I.cos (d + e * x)) ^ j0 = X3 at *
       have hX4 := zpow_ne_zero j0 x2
       generalize (I.ext.fn "f" [d, e]) ^ j0 = X4 at *
       generalize hB1 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * (2 * ↑j1)) = B1 at *
       generalize hB0 : I.cos (d + e * x) = B0 at *
       generalize hB2 : I.sin (d + e * x) = B2 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
       try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
       field_simp
       try field_simp at hB0
       try field_simp at hB1
       try field_simp at hB2
       first
         | done
         | ring1
         | (clear * - q0 hB0 hB1 hB2; grind)
         | grind
         | (clear * - q0 s0 p0 hB0 hB1 hB2 n1 n2 n3; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))

theorem rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected .real :=
  (holdsForAllExponentsWithHeads_substitution_away_from_zeros ⟨rfl, rfl, rfl⟩ rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads]) rfl

theorem rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected .complex :=
  (holdsForAllExponentsWithHeads_substitution_away_from_zeros ⟨rfl, rfl, rfl⟩ rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule021CosPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads]) rfl

theorem rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.conditions rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.body
        [(.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.conditions (undefinedAtZerosOf rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.body
        [(.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]) rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.result rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.integrals rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM (L.restrictedIntegrandHasValueAndPowers_away_from_zeros _ _ _) _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected] at hc hF ⊢
    have := L.fn.sq ((env "d") + (env "e") * x)
    grind
  · have hF := hN.self_of_nhds
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at hz
    slope_values [rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
    casesm* _ ∧ _
    obtain rfl : n2 = 2 * n := by assumption
    obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
    obtain ⟨j1, hj1⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = (2 * ↑j1) := by linear_combination 2 * hj1
    obtain ⟨j2, hj2⟩ : ∃ j : ℤ, p = ↑j := by assumption
    obtain rfl : p = (↑j2) := by linear_combination hj2
    have x0 := L.pow.ne_zero _ _ hz
    have q0 := L.fn.sq (d + e * x)
    have c0 := x0
    have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
    have h1 : P.powDefined (I.sin (d + e * x)) ((2 * ↑j0)) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have k0 : P.pow (I.sin (d + e * x)) ((2 * ↑j0)) = (I.sin (d + e * x)) ^ ((2 * j0) : ℤ) := by
      rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h2 : P.powDefined (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ((↑j2)) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have k1 : P.pow (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ((↑j2)) = (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ (j2 : ℤ) := by
      rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h3 : P.powDefined (I.cos (d + e * x)) ((2 * ↑j1)) := by assumption
    have n3 := L.pow.ne_zero _ _ h3
    have k2 : P.pow (I.cos (d + e * x)) ((2 * ↑j1)) = (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) := by
      rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h4 : P.powDefined (I.cos (d + e * x)) (2 * (2 * ↑j1)) := by assumption
    have n4 := L.pow.ne_zero _ _ h4
    have k3 : P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1)) = (I.cos (d + e * x)) ^ ((4 * j1) : ℤ) := by
      rw [show (2 * (2 * ↑j1) : 𝕜) = (((4 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have hb0 : 1 + I.ext.fn "f" [d, e] ^ 2 * (I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ 2 = 1 + I.tan (d + e * x) ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have p0 : ¬e = 0 := by first | assumption | grind
    have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x2 : I.ext.fn "f" [d, e] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x5 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1)) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x0 x1 x2 x5; grind) | grind)
    have N0 : I.sin (d + e * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x0
    have y0_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have K0 : (I.sin (d + e * x)) ^ ((2 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_0])
    have b2 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x0 x1 x2 x5; grind) | grind)
    have N2 : I.cos (d + e * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x1
    have y2_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K2 : (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b2) (by
        simp only [mul_zpow, one_zpow, y2_1])
    have b3 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x0 x1 x2 x5; grind) | grind)
    have N3 : I.cos (d + e * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x1
    have y3_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((4 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K3 : (I.cos (d + e * x)) ^ ((4 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((4 * j1) : ℤ)) b3) (by
        simp only [mul_zpow, one_zpow, y3_1])
    have b4 : I.ext.fn "f" [d, e] = (I.ext.fn "f" [d, e]) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x0 x1 x2 x5; grind) | grind)
    have N4 : I.ext.fn "f" [d, e] ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x2
    have y4_2 : ((I.ext.fn "f" [d, e]) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.ext.fn "f" [d, e]) ^ (1 : ℤ) * ((I.ext.fn "f" [d, e]) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x2]
      first | done | (congr 1; ring)
    have K4 : (I.ext.fn "f" [d, e]) ^ ((2 * j0 + 1) : ℤ) = ((I.ext.fn "f" [d, e]) ^ (1 : ℤ) * ((I.ext.fn "f" [d, e]) ^ j0) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b4) (by
        simp only [mul_zpow, one_zpow, y4_2])
    have i4 : P.powDefined (I.ext.fn "f" [d, e]) ((2 * ↑j0) + 1) := by
      have := L.pow.int_defined (I.ext.fn "f" [d, e]) ((2 * j0 + 1)) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((2 * j0 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) + 1 by push_cast; ring] at this
    have fi4 := L.alg.ne_zero _ _ i4
    have k4 : P.pow (I.ext.fn "f" [d, e]) ((2 * ↑j0) + 1) = (I.ext.fn "f" [d, e]) ^ ((2 * j0 + 1) : ℤ) := by
      rw [show ((2 * ↑j0) + 1 : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b7 : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x0 x1 x2 x5; grind) | grind)
    have N7 : 1 + I.tan (d + e * x) ^ 2 ≠ 0 := by rw [b7]; exact zpow_ne_zero _ x1
    have y7_1 : ((I.cos (d + e * x)) ^ (-2 : ℤ)) ^ (j1 : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K7 : (1 + I.tan (d + e * x) ^ 2) ^ (j1 : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b7) (by
        simp only [mul_zpow, one_zpow, y7_1])
    have i7 : P.powDefined (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) := by
      have := L.pow.int_defined (1 + I.tan (d + e * x) ^ 2) (j1) (by first | exact N7 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j1 : ℤ)) : 𝕜) = (2 * ↑j1) * 2⁻¹ by push_cast; ring] at this
    have fi7 := L.alg.ne_zero _ _ i7
    have k7 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) = (1 + I.tan (d + e * x) ^ 2) ^ (j1 : ℤ) := by
      rw [show ((2 * ↑j1) * 2⁻¹ : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b8 : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x0 x1 x2 x5; grind) | grind)
    have N8 : 1 + I.tan (d + e * x) ^ 2 ≠ 0 := by rw [b8]; exact zpow_ne_zero _ x1
    have y8_1 : ((I.cos (d + e * x)) ^ (-2 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K8 : (1 + I.tan (d + e * x) ^ 2) ^ ((2 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (-4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b8) (by
        simp only [mul_zpow, one_zpow, y8_1])
    have i8 : P.powDefined (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1)) := by
      have := L.pow.int_defined (1 + I.tan (d + e * x) ^ 2) ((2 * j1)) (by first | exact N8 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((2 * j1) : ℤ)) : 𝕜) = (2 * ↑j1) by push_cast; ring] at this
    have fi8 := L.alg.ne_zero _ _ i8
    have k8 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1)) = (1 + I.tan (d + e * x) ^ 2) ^ ((2 * j1) : ℤ) := by
      rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b9 : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (-2 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x0 x1 x2 x5; grind) | grind)
    have N9 : 1 + I.tan (d + e * x) ^ 2 ≠ 0 := by rw [b9]; exact zpow_ne_zero _ x1
    have y9_1 : ((I.cos (d + e * x)) ^ (-2 : ℤ)) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) = (I.cos (d + e * x)) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K9 : (1 + I.tan (d + e * x) ^ 2) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) = ((I.cos (d + e * x)) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 + 2 * j1 * j2 + 1) : ℤ)) b9) (by
        simp only [mul_zpow, one_zpow, y9_1])
    have i9 : P.powDefined (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1) := by
      have := L.pow.int_defined (1 + I.tan (d + e * x) ^ 2) ((j0 + 2 * j1 * j2 + 1)) (by first | exact N9 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((j0 + 2 * j1 * j2 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1 by push_cast; ring] at this
    have fi9 := L.alg.ne_zero _ _ i9
    have k9 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1) = (1 + I.tan (d + e * x) ^ 2) ^ ((j0 + 2 * j1 * j2 + 1) : ℤ) := by
      rw [show ((2 * ↑j0) * 2⁻¹ + (2 * ↑j1) * (↑j2) + 1 : 𝕜) = (((j0 + 2 * j1 * j2 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b5 : I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹ = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.cos (d + e * x)) ^ (-1 : ℤ) * (I.ext.fn "f" [d, e]) ^ (-1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x0 x1 x2 x5; grind) | grind)
    have N5 : I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹ ≠ 0 := by rw [b5]; exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)) (zpow_ne_zero _ x2)
    have y5_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have y5_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have y5_2 : ((I.ext.fn "f" [d, e]) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.ext.fn "f" [d, e]) ^ j0) ^ (-2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x2]
      first | done | (congr 1; ring)
    have K5 : (I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ ((2 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) * (((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ)) * (((I.ext.fn "f" [d, e]) ^ j0) ^ (-2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b5) (by
        simp only [mul_zpow, one_zpow, y5_0, y5_1, y5_2])
    have i5 : P.powDefined (I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * ↑j0)) := by
      have := L.pow.int_defined (I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * j0)) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show ((((2 * j0) : ℤ)) : 𝕜) = (2 * ↑j0) by push_cast; ring] at this
    have fi5 := L.alg.ne_zero _ _ i5
    have k5 : P.pow (I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * ↑j0)) = (I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ ((2 * j0) : ℤ) := by
      rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have b1 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1)) = (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 c0 p0 x0 x1 x2 x5; grind) | grind)
    have N1 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1)) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x5
    have y1_5 : ((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have b6 : c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1) = (I.cos (d + e * x)) ^ ((-4 * j1) : ℤ) * (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ) := by
      have sp1 : (I.cos (d + e * x)) ^ ((-4 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-4 : ℤ) := by
        simp only [← zpow_mul, ← zpow_add₀ x1]
        first | done | (congr 1; ring)
      simp only [zpow_one, sp1, k2, k3, k7, k8, k9]
      try simp only [K2, K3, K7, K8, K9]
      have hZ00 := zpow_ne_zero j0 x0
      generalize (I.sin (d + e * x)) ^ j0 = Z00 at *
      have hZ10 := zpow_ne_zero j1 x1
      generalize (I.cos (d + e * x)) ^ j1 = Z10 at *
      have hZ11 := zpow_ne_zero j0 x1
      generalize (I.cos (d + e * x)) ^ j0 = Z11 at *
      have hZ12 := zpow_ne_zero (j1*j2) x1
      generalize (I.cos (d + e * x)) ^ (j1*j2) = Z12 at *
      have hZ20 := zpow_ne_zero j0 x2
      generalize (I.ext.fn "f" [d, e]) ^ j0 = Z20 at *
      have hZ50 := zpow_ne_zero j2 x5
      generalize (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ j2 = Z50 at *
      try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]
      field_simp
      first | done | ring1 | (clear * - q0 c0 p0; grind) | grind
    have N6 : c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1) ≠ 0 := by rw [b6]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x5)
    have y6_1 : ((I.cos (d + e * x)) ^ ((-4 * j1) : ℤ)) ^ (j2 : ℤ) = ((I.cos (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have y6_5 : ((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have K6 : (c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1)) ^ (j2 : ℤ) = (((I.cos (d + e * x)) ^ (j1*j2)) ^ (-4 : ℤ)) * (((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ j2) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j2 : ℤ)) b6) (by
        simp only [mul_zpow, one_zpow, y6_1, y6_5])
    have i6 : P.powDefined (c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1)) ((↑j2)) := by
      have := L.pow.int_defined (c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1)) (j2) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j2 : ℤ)) : 𝕜) = (↑j2) by push_cast; ring] at this
    have fi6 := L.alg.ne_zero _ _ i6
    have k6 : P.pow (c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1)) ((↑j2)) = (c + b * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j1) * 2⁻¹) + a * P.pow (1 + I.tan (d + e * x) ^ 2) (2 * ↑j1)) ^ (j2 : ℤ) := by
      rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try simp only [k1, k6]
       try simp only [K6]
       have hX5 := zpow_ne_zero j2 x5
       generalize (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1))) ^ j2 = X5 at *
       try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]
       try simp only [K0, K2, K3, K4, K5, K6, K7, K8, K9]
       have hX0 := zpow_ne_zero j0 x0
       generalize (I.sin (d + e * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j1 x1
       generalize (I.cos (d + e * x)) ^ j1 = X1 at *
       have hX2 := zpow_ne_zero j0 x1
       generalize (I.cos (d + e * x)) ^ j0 = X2 at *
       have hX3 := zpow_ne_zero (j1*j2) x1
       generalize (I.cos (d + e * x)) ^ (j1*j2) = X3 at *
       have hX4 := zpow_ne_zero j0 x2
       generalize (I.ext.fn "f" [d, e]) ^ j0 = X4 at *
       generalize hB1 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * (2 * ↑j1)) = B1 at *
       generalize hB0 : I.sin (d + e * x) = B0 at *
       generalize hB2 : I.cos (d + e * x) = B2 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
       try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
       field_simp
       try field_simp at hB0
       try field_simp at hB1
       try field_simp at hB2
       first
         | done
         | ring1
         | (clear * - q0 hB0 hB1 hB2; grind)
         | grind
         | (clear * - q0 c0 p0 hB0 hB1 hB2 n1 n2 n3; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))

theorem rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected .real :=
  (holdsForAllExponentsWithHeads_substitution_away_from_zeros ⟨rfl, rfl, rfl⟩ rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads]) rfl

theorem rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected .complex :=
  (holdsForAllExponentsWithHeads_substitution_away_from_zeros ⟨rfl, rfl, rfl⟩ rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule022SinPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads]) rfl

theorem rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.conditions rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.body rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.result
      rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.integrals rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  casesm* _ ∧ _
  obtain rfl : n2 = 2 * n := by assumption
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (d + e * x)
  have c0 : I.cos (d + e * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (d + e * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (I.tan (d + e * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.tan (d + e * x)) ((2 * ↑j0 + 1)) = (I.tan (d + e * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * P.pow (f * I.sin (d + e * x)) n + c * P.pow (f * I.sin (d + e * x)) (2 * n)) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (f * I.sin (d + e * x)) (n) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have h4 : P.powDefined (f * I.sin (d + e * x)) (2 * n) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have s0 : I.sin (d + e * x) ≠ 0 := fun h => n1 (by rw [L.fn.tan_eq, h, zero_mul])
  have hb0 : f * I.ext.fn "g" [d, e] * (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) = f * I.sin (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "g" [d, e] ^ 2 * (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ 2 = 1 + -1 * I.sin (d + e * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : I.ext.fn "g" [d, e] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.tan (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N0 : I.tan (d + e * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y0_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y0_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.cos (d + e * x)) ^ (-1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.tan (d + e * x)) ^ ((2 * j0 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) * ((I.cos (d + e * x)) ^ (-1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0, y0_1])
  have b1 : I.ext.fn "g" [d, e] = (I.ext.fn "g" [d, e]) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N1 : I.ext.fn "g" [d, e] ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x3
  have y1_3 : ((I.ext.fn "g" [d, e]) ^ (1 : ℤ)) ^ ((2 * j0 + 2) : ℤ) = (I.ext.fn "g" [d, e]) ^ (2 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (I.ext.fn "g" [d, e]) ^ ((2 * j0 + 2) : ℤ) = ((I.ext.fn "g" [d, e]) ^ (2 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 2) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_3])
  have i1 : P.powDefined (I.ext.fn "g" [d, e]) ((2 * ↑j0 + 1) + 1) := by
    have := L.pow.int_defined (I.ext.fn "g" [d, e]) ((2 * j0 + 2)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 2) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) + 1 by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (I.ext.fn "g" [d, e]) ((2 * ↑j0 + 1) + 1) = (I.ext.fn "g" [d, e]) ^ ((2 * j0 + 2) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) + 1 : 𝕜) = (((2 * j0 + 2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b2 : I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹ = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.ext.fn "g" [d, e]) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N2 : I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹ ≠ 0 := by rw [b2]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x3)
  have y2_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y2_3 : ((I.ext.fn "g" [d, e]) ^ (-1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.ext.fn "g" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K2 : (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ ((2 * j0 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) * ((I.ext.fn "g" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0, y2_3])
  have i2 : P.powDefined (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * ↑j0 + 1)) := by
    have := L.pow.int_defined (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * j0 + 1)) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 1) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) by push_cast; ring] at this
  have fi2 := L.alg.ne_zero _ _ i2
  have k2 : P.pow (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * ↑j0 + 1)) = (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b3 : 1 + -1 * I.sin (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N3 : 1 + -1 * I.sin (d + e * x) ^ 2 ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x1
  have y3_1 : ((I.cos (d + e * x)) ^ (2 : ℤ)) ^ ((j0 + 1) : ℤ) = (I.cos (d + e * x)) ^ (2 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K3 : (1 + -1 * I.sin (d + e * x) ^ 2) ^ ((j0 + 1) : ℤ) = ((I.cos (d + e * x)) ^ (2 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 + 1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_1])
  have i3 : P.powDefined (1 + -1 * I.sin (d + e * x) ^ 2) (((2 * ↑j0 + 1) + 1) * 2⁻¹) := by
    have := L.pow.int_defined (1 + -1 * I.sin (d + e * x) ^ 2) ((j0 + 1)) (by first | exact N3 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((j0 + 1) : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + 1) * 2⁻¹ by push_cast; ring] at this
  have fi3 := L.alg.ne_zero _ _ i3
  have k3 : P.pow (1 + -1 * I.sin (d + e * x) ^ 2) (((2 * ↑j0 + 1) + 1) * 2⁻¹) = (1 + -1 * I.sin (d + e * x) ^ 2) ^ ((j0 + 1) : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + 1) * 2⁻¹ : 𝕜) = (((j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : f ≠ 0 := fun h => n3 (by rw [h, zero_mul])
  have cs0 : I.sin (d + e * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have cs1 : I.sin (d + e * x) ≠ 0 := fun h => n3 (by simp only [h, zero_mul, mul_zero])
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  have gh4 := L.alg.ne_zero _ _ h4
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1, k2, k3]
     try simp only [K0, K1, K2, K3]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (d + e * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x1
     generalize (I.cos (d + e * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j0 x3
     generalize (I.ext.fn "g" [d, e]) ^ j0 = X2 at *
     generalize P.pow (a + b * P.pow (f * I.sin (d + e * x)) n + c * P.pow (f * I.sin (d + e * x)) (2 * n)) (p) = Q0 at *
     generalize P.pow (f * I.sin (d + e * x)) (n) = Q1 at *
     generalize P.pow (f * I.sin (d + e * x)) (2 * n) = Q2 at *
     generalize hB1 : a + b * P.pow (f * I.sin (d + e * x)) n + c * P.pow (f * I.sin (d + e * x)) (2 * n) = B1 at *
     generalize hB2 : f * I.sin (d + e * x) = B2 at *
     generalize hB0 : I.tan (d + e * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 cs1 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 p0 cc0 cs0 cs1 hB0 hB1 hB2 n1 n2 n3; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.heads rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.heads], fun E _ => rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.heads rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.heads], fun E _ => rubi04_01_09Rule025TanPowerTimesPowerOfPowerSumInSinSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.conditions rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.body rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.result
      rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.integrals rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  casesm* _ ∧ _
  obtain rfl : n2 = 2 * n := by assumption
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (d + e * x)
  have s0 : I.sin (d + e * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (d + e * x))
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (I.fn .cot (d + e * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.fn .cot (d + e * x)) ((2 * ↑j0 + 1)) = (I.fn .cot (d + e * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * P.pow (f * I.cos (d + e * x)) n + c * P.pow (f * I.cos (d + e * x)) (2 * n)) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (f * I.cos (d + e * x)) (n) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have h4 : P.powDefined (f * I.cos (d + e * x)) (2 * n) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have c0 : I.cos (d + e * x) ≠ 0 := fun h => n1 (by rw [L.fn.cot_eq, h, zero_mul])
  have hb0 : f * I.ext.fn "g" [d, e] * (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) = f * I.cos (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "g" [d, e] ^ 2 * (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ 2 = 1 + -1 * I.cos (d + e * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : I.ext.fn "g" [d, e] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.fn .cot (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) * (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N0 : I.fn .cot (d + e * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y0_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.sin (d + e * x)) ^ (-1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y0_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.fn .cot (d + e * x)) ^ ((2 * j0 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (-1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ)) * ((I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0, y0_1])
  have b1 : I.ext.fn "g" [d, e] = (I.ext.fn "g" [d, e]) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N1 : I.ext.fn "g" [d, e] ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x3
  have y1_3 : ((I.ext.fn "g" [d, e]) ^ (1 : ℤ)) ^ ((2 * j0 + 2) : ℤ) = (I.ext.fn "g" [d, e]) ^ (2 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (I.ext.fn "g" [d, e]) ^ ((2 * j0 + 2) : ℤ) = ((I.ext.fn "g" [d, e]) ^ (2 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 2) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_3])
  have i1 : P.powDefined (I.ext.fn "g" [d, e]) ((2 * ↑j0 + 1) + 1) := by
    have := L.pow.int_defined (I.ext.fn "g" [d, e]) ((2 * j0 + 2)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 2) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) + 1 by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (I.ext.fn "g" [d, e]) ((2 * ↑j0 + 1) + 1) = (I.ext.fn "g" [d, e]) ^ ((2 * j0 + 2) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) + 1 : 𝕜) = (((2 * j0 + 2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b2 : I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹ = (I.cos (d + e * x)) ^ (1 : ℤ) * (I.ext.fn "g" [d, e]) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N2 : I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹ ≠ 0 := by rw [b2]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x3)
  have y2_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y2_3 : ((I.ext.fn "g" [d, e]) ^ (-1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.ext.fn "g" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K2 : (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ ((2 * j0 + 1) : ℤ) = ((I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) * ((I.ext.fn "g" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_1, y2_3])
  have i2 : P.powDefined (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * ↑j0 + 1)) := by
    have := L.pow.int_defined (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * j0 + 1)) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 1) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) by push_cast; ring] at this
  have fi2 := L.alg.ne_zero _ _ i2
  have k2 : P.pow (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * ↑j0 + 1)) = (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b3 : 1 + -1 * I.cos (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N3 : 1 + -1 * I.cos (d + e * x) ^ 2 ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x0
  have y3_0 : ((I.sin (d + e * x)) ^ (2 : ℤ)) ^ ((j0 + 1) : ℤ) = (I.sin (d + e * x)) ^ (2 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K3 : (1 + -1 * I.cos (d + e * x) ^ 2) ^ ((j0 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (2 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 + 1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_0])
  have i3 : P.powDefined (1 + -1 * I.cos (d + e * x) ^ 2) (((2 * ↑j0 + 1) + 1) * 2⁻¹) := by
    have := L.pow.int_defined (1 + -1 * I.cos (d + e * x) ^ 2) ((j0 + 1)) (by first | exact N3 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((j0 + 1) : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + 1) * 2⁻¹ by push_cast; ring] at this
  have fi3 := L.alg.ne_zero _ _ i3
  have k3 : P.pow (1 + -1 * I.cos (d + e * x) ^ 2) (((2 * ↑j0 + 1) + 1) * 2⁻¹) = (1 + -1 * I.cos (d + e * x) ^ 2) ^ ((j0 + 1) : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + 1) * 2⁻¹ : 𝕜) = (((j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : f ≠ 0 := fun h => n3 (by rw [h, zero_mul])
  have cs0 : I.cos (d + e * x) ≠ 0 := fun h => n1 (by simp only [L.fn.cot_eq, h, zero_mul, mul_zero])
  have cs1 : I.cos (d + e * x) ≠ 0 := fun h => n3 (by simp only [h, zero_mul, mul_zero])
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  have gh4 := L.alg.ne_zero _ _ h4
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1, k2, k3]
     try simp only [K0, K1, K2, K3]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (d + e * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x1
     generalize (I.cos (d + e * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j0 x3
     generalize (I.ext.fn "g" [d, e]) ^ j0 = X2 at *
     generalize P.pow (a + b * P.pow (f * I.cos (d + e * x)) n + c * P.pow (f * I.cos (d + e * x)) (2 * n)) (p) = Q0 at *
     generalize P.pow (f * I.cos (d + e * x)) (n) = Q1 at *
     generalize P.pow (f * I.cos (d + e * x)) (2 * n) = Q2 at *
     generalize hB1 : a + b * P.pow (f * I.cos (d + e * x)) n + c * P.pow (f * I.cos (d + e * x)) (2 * n) = B1 at *
     generalize hB0 : I.fn .cot (d + e * x) = B0 at *
     generalize hB2 : f * I.cos (d + e * x) = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 cs1 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 p0 cc0 cs0 cs1 hB0 hB1 hB2 n1 n2 n3; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.heads rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.heads], fun E _ => rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.heads rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.heads], fun E _ => rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.conditions rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.body rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.result
      rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.integrals rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  casesm* _ ∧ _
  obtain rfl : n2 = 2 * n := by assumption
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (d + e * x)
  have s0 : I.sin (d + e * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (d + e * x))
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (I.fn .cot (d + e * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.fn .cot (d + e * x)) ((2 * ↑j0 + 1)) = (I.fn .cot (d + e * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * P.pow (f * I.sin (d + e * x)) n + c * P.pow (f * I.sin (d + e * x)) (2 * n)) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (f * I.sin (d + e * x)) (n) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have h4 : P.powDefined (f * I.sin (d + e * x)) (2 * n) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have c0 : I.cos (d + e * x) ≠ 0 := fun h => n1 (by rw [L.fn.cot_eq, h, zero_mul])
  have hb0 : f * I.ext.fn "g" [d, e] * (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) = f * I.sin (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "g" [d, e] ^ 2 * (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ 2 = 1 + -1 * I.sin (d + e * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : I.ext.fn "g" [d, e] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.fn .cot (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) * (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N0 : I.fn .cot (d + e * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y0_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.sin (d + e * x)) ^ (-1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y0_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.fn .cot (d + e * x)) ^ ((2 * j0 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (-1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ)) * ((I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0, y0_1])
  have b1 : I.ext.fn "g" [d, e] = (I.ext.fn "g" [d, e]) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N1 : I.ext.fn "g" [d, e] ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x3
  have y1_3 : ((I.ext.fn "g" [d, e]) ^ (1 : ℤ)) ^ ((-2 * j0) : ℤ) = ((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (I.ext.fn "g" [d, e]) ^ ((-2 * j0) : ℤ) = (((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-2 * j0) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_3])
  have i1 : P.powDefined (I.ext.fn "g" [d, e]) (1 + -1 * (2 * ↑j0 + 1)) := by
    have := L.pow.int_defined (I.ext.fn "g" [d, e]) ((-2 * j0)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((-2 * j0) : ℤ)) : 𝕜) = 1 + -1 * (2 * ↑j0 + 1) by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (I.ext.fn "g" [d, e]) (1 + -1 * (2 * ↑j0 + 1)) = (I.ext.fn "g" [d, e]) ^ ((-2 * j0) : ℤ) := by
    rw [show (1 + -1 * (2 * ↑j0 + 1) : 𝕜) = (((-2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b2 : 1 + -1 * I.sin (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N2 : 1 + -1 * I.sin (d + e * x) ^ 2 ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x1
  have y2_1 : ((I.cos (d + e * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K2 : (1 + -1 * I.sin (d + e * x) ^ 2) ^ (j0 : ℤ) = (((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_1])
  have i2 : P.powDefined (1 + -1 * I.sin (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) := by
    have := L.pow.int_defined (1 + -1 * I.sin (d + e * x) ^ 2) (j0) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ by push_cast; ring] at this
  have fi2 := L.alg.ne_zero _ _ i2
  have k2 : P.pow (1 + -1 * I.sin (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) = (1 + -1 * I.sin (d + e * x) ^ 2) ^ (j0 : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b3 : I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹ = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.ext.fn "g" [d, e]) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N3 : I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹ ≠ 0 := by rw [b3]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x3)
  have y3_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y3_3 : ((I.ext.fn "g" [d, e]) ^ (-1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.ext.fn "g" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K3 : (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ ((2 * j0 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) * ((I.ext.fn "g" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_0, y3_3])
  have i3 : P.powDefined (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * ↑j0 + 1)) := by
    have := L.pow.int_defined (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * j0 + 1)) (by first | exact N3 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 1) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) by push_cast; ring] at this
  have fi3 := L.alg.ne_zero _ _ i3
  have k3 : P.pow (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * ↑j0 + 1)) = (I.sin (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : f ≠ 0 := fun h => n3 (by rw [h, zero_mul])
  have cs0 : I.cos (d + e * x) ≠ 0 := fun h => n1 (by simp only [L.fn.cot_eq, h, zero_mul, mul_zero])
  have cs1 : I.sin (d + e * x) ≠ 0 := fun h => n3 (by simp only [h, zero_mul, mul_zero])
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  have gh4 := L.alg.ne_zero _ _ h4
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1, k2, k3]
     try simp only [K0, K1, K2, K3]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (d + e * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x1
     generalize (I.cos (d + e * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j0 x3
     generalize (I.ext.fn "g" [d, e]) ^ j0 = X2 at *
     generalize P.pow (a + b * P.pow (f * I.sin (d + e * x)) n + c * P.pow (f * I.sin (d + e * x)) (2 * n)) (p) = Q0 at *
     generalize P.pow (f * I.sin (d + e * x)) (n) = Q1 at *
     generalize P.pow (f * I.sin (d + e * x)) (2 * n) = Q2 at *
     generalize hB1 : a + b * P.pow (f * I.sin (d + e * x)) n + c * P.pow (f * I.sin (d + e * x)) (2 * n) = B1 at *
     generalize hB0 : I.fn .cot (d + e * x) = B0 at *
     generalize hB2 : f * I.sin (d + e * x) = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 cs1 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 p0 cc0 cs0 cs1 hB0 hB1 hB2 n1 n2 n3; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.heads rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.heads], fun E _ => rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.heads rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected.heads], fun E _ => rubi04_01_09Rule035CotPowerTimesPowerOfPowerSumInSinSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.conditions rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.body rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.result
      rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.integrals rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  casesm* _ ∧ _
  obtain rfl : n2 = 2 * n := by assumption
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (d + e * x)
  have c0 : I.cos (d + e * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (d + e * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (I.tan (d + e * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.tan (d + e * x)) ((2 * ↑j0 + 1)) = (I.tan (d + e * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * P.pow (f * I.cos (d + e * x)) n + c * P.pow (f * I.cos (d + e * x)) (2 * n)) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (f * I.cos (d + e * x)) (n) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have h4 : P.powDefined (f * I.cos (d + e * x)) (2 * n) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have s0 : I.sin (d + e * x) ≠ 0 := fun h => n1 (by rw [L.fn.tan_eq, h, zero_mul])
  have hb0 : f * I.ext.fn "g" [d, e] * (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) = f * I.cos (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "g" [d, e] ^ 2 * (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ 2 = 1 + -1 * I.cos (d + e * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : I.ext.fn "g" [d, e] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.tan (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N0 : I.tan (d + e * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y0_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y0_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.cos (d + e * x)) ^ (-1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.tan (d + e * x)) ^ ((2 * j0 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) * ((I.cos (d + e * x)) ^ (-1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0, y0_1])
  have b1 : I.ext.fn "g" [d, e] = (I.ext.fn "g" [d, e]) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N1 : I.ext.fn "g" [d, e] ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x3
  have y1_3 : ((I.ext.fn "g" [d, e]) ^ (1 : ℤ)) ^ ((-2 * j0) : ℤ) = ((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (I.ext.fn "g" [d, e]) ^ ((-2 * j0) : ℤ) = (((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-2 * j0) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_3])
  have i1 : P.powDefined (I.ext.fn "g" [d, e]) (1 + -1 * (2 * ↑j0 + 1)) := by
    have := L.pow.int_defined (I.ext.fn "g" [d, e]) ((-2 * j0)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((-2 * j0) : ℤ)) : 𝕜) = 1 + -1 * (2 * ↑j0 + 1) by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (I.ext.fn "g" [d, e]) (1 + -1 * (2 * ↑j0 + 1)) = (I.ext.fn "g" [d, e]) ^ ((-2 * j0) : ℤ) := by
    rw [show (1 + -1 * (2 * ↑j0 + 1) : 𝕜) = (((-2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b2 : 1 + -1 * I.cos (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N2 : 1 + -1 * I.cos (d + e * x) ^ 2 ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x0
  have y2_0 : ((I.sin (d + e * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K2 : (1 + -1 * I.cos (d + e * x) ^ 2) ^ (j0 : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0])
  have i2 : P.powDefined (1 + -1 * I.cos (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) := by
    have := L.pow.int_defined (1 + -1 * I.cos (d + e * x) ^ 2) (j0) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ by push_cast; ring] at this
  have fi2 := L.alg.ne_zero _ _ i2
  have k2 : P.pow (1 + -1 * I.cos (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) = (1 + -1 * I.cos (d + e * x) ^ 2) ^ (j0 : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b3 : I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹ = (I.cos (d + e * x)) ^ (1 : ℤ) * (I.ext.fn "g" [d, e]) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N3 : I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹ ≠ 0 := by rw [b3]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x3)
  have y3_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y3_3 : ((I.ext.fn "g" [d, e]) ^ (-1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.ext.fn "g" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K3 : (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ ((2 * j0 + 1) : ℤ) = ((I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) * ((I.ext.fn "g" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "g" [d, e]) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_1, y3_3])
  have i3 : P.powDefined (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * ↑j0 + 1)) := by
    have := L.pow.int_defined (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * j0 + 1)) (by first | exact N3 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 1) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) by push_cast; ring] at this
  have fi3 := L.alg.ne_zero _ _ i3
  have k3 : P.pow (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ((2 * ↑j0 + 1)) = (I.cos (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : f ≠ 0 := fun h => n3 (by rw [h, zero_mul])
  have cs0 : I.sin (d + e * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have cs1 : I.cos (d + e * x) ≠ 0 := fun h => n3 (by simp only [h, zero_mul, mul_zero])
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  have gh4 := L.alg.ne_zero _ _ h4
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1, k2, k3]
     try simp only [K0, K1, K2, K3]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (d + e * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x1
     generalize (I.cos (d + e * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j0 x3
     generalize (I.ext.fn "g" [d, e]) ^ j0 = X2 at *
     generalize P.pow (a + b * P.pow (f * I.cos (d + e * x)) n + c * P.pow (f * I.cos (d + e * x)) (2 * n)) (p) = Q0 at *
     generalize P.pow (f * I.cos (d + e * x)) (n) = Q1 at *
     generalize P.pow (f * I.cos (d + e * x)) (2 * n) = Q2 at *
     generalize hB1 : a + b * P.pow (f * I.cos (d + e * x)) n + c * P.pow (f * I.cos (d + e * x)) (2 * n) = B1 at *
     generalize hB2 : f * I.cos (d + e * x) = B2 at *
     generalize hB0 : I.tan (d + e * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 cs1 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 p0 cc0 cs0 cs1 hB0 hB1 hB2 n1 n2 n3; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.heads rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.heads], fun E _ => rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.heads rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.heads], fun E _ => rubi04_01_09Rule036TanPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
