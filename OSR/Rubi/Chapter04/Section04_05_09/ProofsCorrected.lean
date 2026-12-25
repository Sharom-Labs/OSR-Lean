module

public import OSR.Rubi.Chapter04.Section04_05_09.StatedCorrected
public import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.5.9: corrected substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.conditions rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.body rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.result
      rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.integrals rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  casesm* _ ∧ _
  obtain rfl : n2 = 2 * n := by assumption
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (↑j1) := by linear_combination hj1
  obtain ⟨j2, hj2⟩ : ∃ j : ℤ, p = ↑j := by assumption
  obtain rfl : p = (↑j2) := by linear_combination hj2
  have q0 := L.fn.sq (d + e * x)
  have c0 : I.cos (d + e * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (d + e * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have h1 : P.powDefined (I.sin (d + e * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.sin (d + e * x)) ((2 * ↑j0 + 1)) = (I.sin (d + e * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ((↑j2)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have k1 : P.pow (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ((↑j2)) = (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) := by
    rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h3 : P.powDefined (I.fn .sec (d + e * x)) ((↑j1)) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have k2 : P.pow (I.fn .sec (d + e * x)) ((↑j1)) = (I.fn .sec (d + e * x)) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h4 : P.powDefined (I.fn .sec (d + e * x)) (2 * (↑j1)) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have k3 : P.pow (I.fn .sec (d + e * x)) (2 * (↑j1)) = (I.fn .sec (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show (2 * (↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have hb0 : I.ext.fn "f" [d, e] * (I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) = I.cos (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * (I.ext.fn "f" [d, e] ^ 2 * (I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ 2) = 1 + -1 * I.cos (d + e * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x4 : a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1)) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 x0 x1 x4; grind) | grind)
  have N0 : I.sin (d + e * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x0
  have y0_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K0 : (I.sin (d + e * x)) ^ ((2 * j0 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0])
  have b6 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 x0 x1 x4; grind) | grind)
  have N6 : I.cos (d + e * x) ≠ 0 := by rw [b6]; exact zpow_ne_zero _ x1
  have y6_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have i6 : P.powDefined (I.cos (d + e * x)) ((↑j1)) := by
    have := L.pow.int_defined (I.cos (d + e * x)) (j1) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
  have fi6 := L.alg.ne_zero _ _ i6
  have k6 : P.pow (I.cos (d + e * x)) ((↑j1)) = (I.cos (d + e * x)) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b7 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 x0 x1 x4; grind) | grind)
  have N7 : I.cos (d + e * x) ≠ 0 := by rw [b7]; exact zpow_ne_zero _ x1
  have y7_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K7 : (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b7) (by
      simp only [mul_zpow, one_zpow, y7_1])
  have i7 : P.powDefined (I.cos (d + e * x)) (2 * (↑j1)) := by
    have := L.pow.int_defined (I.cos (d + e * x)) ((2 * j1)) (by first | exact N7 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j1) : ℤ)) : 𝕜) = 2 * (↑j1) by push_cast; ring] at this
  have fi7 := L.alg.ne_zero _ _ i7
  have k7 : P.pow (I.cos (d + e * x)) (2 * (↑j1)) = (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show (2 * (↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b8 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 x0 x1 x4; grind) | grind)
  have N8 : I.cos (d + e * x) ≠ 0 := by rw [b8]; exact zpow_ne_zero _ x1
  have y8_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1 * j2) : ℤ) = ((I.cos (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K8 : (I.cos (d + e * x)) ^ ((2 * j1 * j2) : ℤ) = (((I.cos (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1 * j2) : ℤ)) b8) (by
      simp only [mul_zpow, one_zpow, y8_1])
  have i8 : P.powDefined (I.cos (d + e * x)) (2 * (↑j1) * (↑j2)) := by
    have := L.pow.int_defined (I.cos (d + e * x)) ((2 * j1 * j2)) (by first | exact N8 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j1 * j2) : ℤ)) : 𝕜) = 2 * (↑j1) * (↑j2) by push_cast; ring] at this
  have fi8 := L.alg.ne_zero _ _ i8
  have k8 : P.pow (I.cos (d + e * x)) (2 * (↑j1) * (↑j2)) = (I.cos (d + e * x)) ^ ((2 * j1 * j2) : ℤ) := by
    rw [show (2 * (↑j1) * (↑j2) : 𝕜) = (((2 * j1 * j2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b2 : I.fn .sec (d + e * x) = (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 x0 x1 x4; grind) | grind)
  have N2 : I.fn .sec (d + e * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x1
  have y2_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ (j1 : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K2 : (I.fn .sec (d + e * x)) ^ (j1 : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_1])
  have b3 : I.fn .sec (d + e * x) = (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 x0 x1 x4; grind) | grind)
  have N3 : I.fn .sec (d + e * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x1
  have y3_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K3 : (I.fn .sec (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_1])
  have b4 : 1 + -1 * I.cos (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 x0 x1 x4; grind) | grind)
  have N4 : 1 + -1 * I.cos (d + e * x) ^ 2 ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x0
  have y4_0 : ((I.sin (d + e * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K4 : (1 + -1 * I.cos (d + e * x) ^ 2) ^ (j0 : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b4) (by
      simp only [mul_zpow, one_zpow, y4_0])
  have i4 : P.powDefined (1 + -1 * I.cos (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) := by
    have := L.pow.int_defined (1 + -1 * I.cos (d + e * x) ^ 2) (j0) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ by push_cast; ring] at this
  have fi4 := L.alg.ne_zero _ _ i4
  have k4 : P.pow (1 + -1 * I.cos (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) = (1 + -1 * I.cos (d + e * x) ^ 2) ^ (j0 : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b5 : c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1)) = (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) * (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ) := by
    have sp1 : (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    simp only [zpow_one, sp1, k2, k3, k6, k7, k8]
    try simp only [K2, K3, K7, K8]
    have hZ00 := zpow_ne_zero j0 x0
    generalize (I.sin (d + e * x)) ^ j0 = Z00 at *
    have hZ10 := zpow_ne_zero j1 x1
    generalize (I.cos (d + e * x)) ^ j1 = Z10 at *
    have hZ11 := zpow_ne_zero (j1*j2) x1
    generalize (I.cos (d + e * x)) ^ (j1*j2) = Z11 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]
    field_simp
    first | done | ring1 | (clear * - q0 c0 p0; grind) | grind
  have N5 : c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1)) ≠ 0 := by rw [b5]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x4)
  have y5_1 : ((I.cos (d + e * x)) ^ ((2 * j1) : ℤ)) ^ (j2 : ℤ) = ((I.cos (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y5_4 : ((a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have K5 : (c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) = (((I.cos (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ)) * (((a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j2 : ℤ)) b5) (by
      simp only [mul_zpow, one_zpow, y5_1, y5_4])
  have i5 : P.powDefined (c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1))) ((↑j2)) := by
    have := L.pow.int_defined (c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1))) (j2) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j2 : ℤ)) : 𝕜) = (↑j2) by push_cast; ring] at this
  have fi5 := L.alg.ne_zero _ _ i5
  have k5 : P.pow (c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1))) ((↑j2)) = (c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) := by
    rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b1 : a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1)) = (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 x0 x1 x4; grind) | grind)
  have N1 : a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1)) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x4
  have y1_4 : ((a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k1, k5]
     try simp only [K5]
     have hX3 := zpow_ne_zero j2 x4
     generalize (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ j2 = X3 at *
     try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8]
     try simp only [K0, K2, K3, K4, K5, K7, K8]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (d + e * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j1 x1
     generalize (I.cos (d + e * x)) ^ j1 = X1 at *
     have hX2 := zpow_ne_zero (j1*j2) x1
     generalize (I.cos (d + e * x)) ^ (j1*j2) = X2 at *
     generalize hB1 : a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1)) = B1 at *
     generalize hB2 : I.fn .sec (d + e * x) = B2 at *
     generalize hB0 : I.sin (d + e * x) = B0 at *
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
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.heads rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.heads], fun E _ => rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.heads rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.heads], fun E _ => rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected.conditions rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected.body rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected.result
      rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected.integrals rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  casesm* _ ∧ _
  obtain rfl : n2 = 2 * n := by assumption
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (↑j1) := by linear_combination hj1
  obtain ⟨j2, hj2⟩ : ∃ j : ℤ, p = ↑j := by assumption
  obtain rfl : p = (↑j2) := by linear_combination hj2
  have q0 := L.fn.sq (d + e * x)
  have s0 : I.sin (d + e * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (d + e * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have h1 : P.powDefined (I.cos (d + e * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.cos (d + e * x)) ((2 * ↑j0 + 1)) = (I.cos (d + e * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ((↑j2)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have k1 : P.pow (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ((↑j2)) = (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) := by
    rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h3 : P.powDefined (I.fn .csc (d + e * x)) ((↑j1)) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have k2 : P.pow (I.fn .csc (d + e * x)) ((↑j1)) = (I.fn .csc (d + e * x)) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h4 : P.powDefined (I.fn .csc (d + e * x)) (2 * (↑j1)) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have k3 : P.pow (I.fn .csc (d + e * x)) (2 * (↑j1)) = (I.fn .csc (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show (2 * (↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have hb0 : I.ext.fn "f" [d, e] * (I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) = I.sin (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * (I.ext.fn "f" [d, e] ^ 2 * (I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ 2) = 1 + -1 * I.sin (d + e * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x4 : a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1)) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 s0 p0 x0 x1 x4; grind) | grind)
  have N0 : I.cos (d + e * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
  have y0_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.cos (d + e * x)) ^ ((2 * j0 + 1) : ℤ) = ((I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_1])
  have b6 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 s0 p0 x0 x1 x4; grind) | grind)
  have N6 : I.sin (d + e * x) ≠ 0 := by rw [b6]; exact zpow_ne_zero _ x0
  have y6_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have i6 : P.powDefined (I.sin (d + e * x)) ((↑j1)) := by
    have := L.pow.int_defined (I.sin (d + e * x)) (j1) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
  have fi6 := L.alg.ne_zero _ _ i6
  have k6 : P.pow (I.sin (d + e * x)) ((↑j1)) = (I.sin (d + e * x)) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b7 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 s0 p0 x0 x1 x4; grind) | grind)
  have N7 : I.sin (d + e * x) ≠ 0 := by rw [b7]; exact zpow_ne_zero _ x0
  have y7_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K7 : (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b7) (by
      simp only [mul_zpow, one_zpow, y7_0])
  have i7 : P.powDefined (I.sin (d + e * x)) (2 * (↑j1)) := by
    have := L.pow.int_defined (I.sin (d + e * x)) ((2 * j1)) (by first | exact N7 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j1) : ℤ)) : 𝕜) = 2 * (↑j1) by push_cast; ring] at this
  have fi7 := L.alg.ne_zero _ _ i7
  have k7 : P.pow (I.sin (d + e * x)) (2 * (↑j1)) = (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show (2 * (↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b8 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 s0 p0 x0 x1 x4; grind) | grind)
  have N8 : I.sin (d + e * x) ≠ 0 := by rw [b8]; exact zpow_ne_zero _ x0
  have y8_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1 * j2) : ℤ) = ((I.sin (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K8 : (I.sin (d + e * x)) ^ ((2 * j1 * j2) : ℤ) = (((I.sin (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1 * j2) : ℤ)) b8) (by
      simp only [mul_zpow, one_zpow, y8_0])
  have i8 : P.powDefined (I.sin (d + e * x)) (2 * (↑j1) * (↑j2)) := by
    have := L.pow.int_defined (I.sin (d + e * x)) ((2 * j1 * j2)) (by first | exact N8 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j1 * j2) : ℤ)) : 𝕜) = 2 * (↑j1) * (↑j2) by push_cast; ring] at this
  have fi8 := L.alg.ne_zero _ _ i8
  have k8 : P.pow (I.sin (d + e * x)) (2 * (↑j1) * (↑j2)) = (I.sin (d + e * x)) ^ ((2 * j1 * j2) : ℤ) := by
    rw [show (2 * (↑j1) * (↑j2) : 𝕜) = (((2 * j1 * j2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b2 : I.fn .csc (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 s0 p0 x0 x1 x4; grind) | grind)
  have N2 : I.fn .csc (d + e * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x0
  have y2_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ (j1 : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K2 : (I.fn .csc (d + e * x)) ^ (j1 : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0])
  have b3 : I.fn .csc (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 s0 p0 x0 x1 x4; grind) | grind)
  have N3 : I.fn .csc (d + e * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x0
  have y3_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K3 : (I.fn .csc (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_0])
  have b4 : 1 + -1 * I.sin (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 s0 p0 x0 x1 x4; grind) | grind)
  have N4 : 1 + -1 * I.sin (d + e * x) ^ 2 ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x1
  have y4_1 : ((I.cos (d + e * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K4 : (1 + -1 * I.sin (d + e * x) ^ 2) ^ (j0 : ℤ) = (((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b4) (by
      simp only [mul_zpow, one_zpow, y4_1])
  have i4 : P.powDefined (1 + -1 * I.sin (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) := by
    have := L.pow.int_defined (1 + -1 * I.sin (d + e * x) ^ 2) (j0) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ by push_cast; ring] at this
  have fi4 := L.alg.ne_zero _ _ i4
  have k4 : P.pow (1 + -1 * I.sin (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) = (1 + -1 * I.sin (d + e * x) ^ 2) ^ (j0 : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b5 : c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1)) = (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) * (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ) := by
    have sp0 : (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    simp only [zpow_one, sp0, k2, k3, k6, k7, k8]
    try simp only [K2, K3, K7, K8]
    have hZ00 := zpow_ne_zero j1 x0
    generalize (I.sin (d + e * x)) ^ j1 = Z00 at *
    have hZ01 := zpow_ne_zero (j1*j2) x0
    generalize (I.sin (d + e * x)) ^ (j1*j2) = Z01 at *
    have hZ10 := zpow_ne_zero j0 x1
    generalize (I.cos (d + e * x)) ^ j0 = Z10 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]
    field_simp
    first | done | ring1 | (clear * - q0 s0 p0; grind) | grind
  have N5 : c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1)) ≠ 0 := by rw [b5]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x4)
  have y5_0 : ((I.sin (d + e * x)) ^ ((2 * j1) : ℤ)) ^ (j2 : ℤ) = ((I.sin (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y5_4 : ((a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have K5 : (c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) = (((I.sin (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ)) * (((a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j2 : ℤ)) b5) (by
      simp only [mul_zpow, one_zpow, y5_0, y5_4])
  have i5 : P.powDefined (c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1))) ((↑j2)) := by
    have := L.pow.int_defined (c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1))) (j2) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j2 : ℤ)) : 𝕜) = (↑j2) by push_cast; ring] at this
  have fi5 := L.alg.ne_zero _ _ i5
  have k5 : P.pow (c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1))) ((↑j2)) = (c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) := by
    rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b1 : a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1)) = (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 s0 p0 x0 x1 x4; grind) | grind)
  have N1 : a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1)) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x4
  have y1_4 : ((a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k1, k5]
     try simp only [K5]
     have hX3 := zpow_ne_zero j2 x4
     generalize (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ j2 = X3 at *
     try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8]
     try simp only [K0, K2, K3, K4, K5, K7, K8]
     have hX0 := zpow_ne_zero j1 x0
     generalize (I.sin (d + e * x)) ^ j1 = X0 at *
     have hX1 := zpow_ne_zero (j1*j2) x0
     generalize (I.sin (d + e * x)) ^ (j1*j2) = X1 at *
     have hX2 := zpow_ne_zero j0 x1
     generalize (I.cos (d + e * x)) ^ j0 = X2 at *
     generalize hB1 : a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1)) = B1 at *
     generalize hB2 : I.fn .csc (d + e * x) = B2 at *
     generalize hB0 : I.cos (d + e * x) = B0 at *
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
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected.heads rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected.heads], fun E _ => rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected.heads rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected.heads], fun E _ => rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.conditions rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.body rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.result
      rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.integrals rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  casesm* _ ∧ _
  obtain rfl : n2 = 2 * n := by assumption
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (↑j1) := by linear_combination hj1
  obtain ⟨j2, hj2⟩ : ∃ j : ℤ, p = ↑j := by assumption
  obtain rfl : p = (↑j2) := by linear_combination hj2
  have q0 := L.fn.sq (d + e * x)
  have c0 : I.cos (d + e * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (d + e * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (I.tan (d + e * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.tan (d + e * x)) ((2 * ↑j0 + 1)) = (I.tan (d + e * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ((↑j2)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have k1 : P.pow (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ((↑j2)) = (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) := by
    rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h3 : P.powDefined (I.fn .sec (d + e * x)) ((↑j1)) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have k2 : P.pow (I.fn .sec (d + e * x)) ((↑j1)) = (I.fn .sec (d + e * x)) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h4 : P.powDefined (I.fn .sec (d + e * x)) (2 * (↑j1)) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have k3 : P.pow (I.fn .sec (d + e * x)) (2 * (↑j1)) = (I.fn .sec (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show (2 * (↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have s0 : I.sin (d + e * x) ≠ 0 := fun h => n1 (by rw [L.fn.tan_eq, h, zero_mul])
  have hb0 : I.ext.fn "f" [d, e] * (I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) = I.cos (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * (I.ext.fn "f" [d, e] ^ 2 * (I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ 2) = 1 + -1 * I.cos (d + e * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : I.ext.fn "f" [d, e] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x5 : a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1)) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.tan (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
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
  have b7 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N7 : I.cos (d + e * x) ≠ 0 := by rw [b7]; exact zpow_ne_zero _ x1
  have y7_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have i7 : P.powDefined (I.cos (d + e * x)) ((↑j1)) := by
    have := L.pow.int_defined (I.cos (d + e * x)) (j1) (by first | exact N7 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
  have fi7 := L.alg.ne_zero _ _ i7
  have k7 : P.pow (I.cos (d + e * x)) ((↑j1)) = (I.cos (d + e * x)) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b8 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N8 : I.cos (d + e * x) ≠ 0 := by rw [b8]; exact zpow_ne_zero _ x1
  have y8_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K8 : (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b8) (by
      simp only [mul_zpow, one_zpow, y8_1])
  have i8 : P.powDefined (I.cos (d + e * x)) (2 * (↑j1)) := by
    have := L.pow.int_defined (I.cos (d + e * x)) ((2 * j1)) (by first | exact N8 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j1) : ℤ)) : 𝕜) = 2 * (↑j1) by push_cast; ring] at this
  have fi8 := L.alg.ne_zero _ _ i8
  have k8 : P.pow (I.cos (d + e * x)) (2 * (↑j1)) = (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show (2 * (↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b4 : I.ext.fn "f" [d, e] = (I.ext.fn "f" [d, e]) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N4 : I.ext.fn "f" [d, e] ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x2
  have y4_2 : ((I.ext.fn "f" [d, e]) ^ (1 : ℤ)) ^ ((2 * j0 + 2 * j1 * j2) : ℤ) = ((I.ext.fn "f" [d, e]) ^ j0) ^ (2 : ℤ) * ((I.ext.fn "f" [d, e]) ^ (j1*j2)) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K4 : (I.ext.fn "f" [d, e]) ^ ((2 * j0 + 2 * j1 * j2) : ℤ) = (((I.ext.fn "f" [d, e]) ^ j0) ^ (2 : ℤ) * ((I.ext.fn "f" [d, e]) ^ (j1*j2)) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 2 * j1 * j2) : ℤ)) b4) (by
      simp only [mul_zpow, one_zpow, y4_2])
  have i4 : P.powDefined (I.ext.fn "f" [d, e]) ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) + -1) := by
    have := L.pow.int_defined (I.ext.fn "f" [d, e]) ((2 * j0 + 2 * j1 * j2)) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 2 * j1 * j2) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) + -1 by push_cast; ring] at this
  have fi4 := L.alg.ne_zero _ _ i4
  have k4 : P.pow (I.ext.fn "f" [d, e]) ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) + -1) = (I.ext.fn "f" [d, e]) ^ ((2 * j0 + 2 * j1 * j2) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) + -1 : 𝕜) = (((2 * j0 + 2 * j1 * j2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b2 : I.fn .sec (d + e * x) = (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N2 : I.fn .sec (d + e * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x1
  have y2_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ (j1 : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K2 : (I.fn .sec (d + e * x)) ^ (j1 : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_1])
  have b3 : I.fn .sec (d + e * x) = (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N3 : I.fn .sec (d + e * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x1
  have y3_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K3 : (I.fn .sec (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_1])
  have b5 : 1 + -1 * I.cos (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N5 : 1 + -1 * I.cos (d + e * x) ^ 2 ≠ 0 := by rw [b5]; exact zpow_ne_zero _ x0
  have y5_0 : ((I.sin (d + e * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K5 : (1 + -1 * I.cos (d + e * x) ^ 2) ^ (j0 : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b5) (by
      simp only [mul_zpow, one_zpow, y5_0])
  have i5 : P.powDefined (1 + -1 * I.cos (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) := by
    have := L.pow.int_defined (1 + -1 * I.cos (d + e * x) ^ 2) (j0) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ by push_cast; ring] at this
  have fi5 := L.alg.ne_zero _ _ i5
  have k5 : P.pow (1 + -1 * I.cos (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) = (1 + -1 * I.cos (d + e * x) ^ 2) ^ (j0 : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b9 : I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹ = (I.cos (d + e * x)) ^ (1 : ℤ) * (I.ext.fn "f" [d, e]) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N9 : I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹ ≠ 0 := by rw [b9]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x2)
  have y9_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 2 * j1 * j2 + 1) : ℤ) = (I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) * ((I.cos (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y9_2 : ((I.ext.fn "f" [d, e]) ^ (-1 : ℤ)) ^ ((2 * j0 + 2 * j1 * j2 + 1) : ℤ) = (I.ext.fn "f" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "f" [d, e]) ^ j0) ^ (-2 : ℤ) * ((I.ext.fn "f" [d, e]) ^ (j1*j2)) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K9 : (I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ ((2 * j0 + 2 * j1 * j2 + 1) : ℤ) = ((I.cos (d + e * x)) ^ (1 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) * ((I.cos (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ)) * ((I.ext.fn "f" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "f" [d, e]) ^ j0) ^ (-2 : ℤ) * ((I.ext.fn "f" [d, e]) ^ (j1*j2)) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 2 * j1 * j2 + 1) : ℤ)) b9) (by
      simp only [mul_zpow, one_zpow, y9_1, y9_2])
  have i9 : P.powDefined (I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2)) := by
    have := L.pow.int_defined (I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * j0 + 2 * j1 * j2 + 1)) (by first | exact N9 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 2 * j1 * j2 + 1) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) by push_cast; ring] at this
  have fi9 := L.alg.ne_zero _ _ i9
  have k9 : P.pow (I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2)) = (I.cos (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ ((2 * j0 + 2 * j1 * j2 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) : 𝕜) = (((2 * j0 + 2 * j1 * j2 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b6 : c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1)) = (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) * (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ) := by
    have sp1 : (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    simp only [zpow_one, sp1, k2, k3, k7, k8]
    try simp only [K2, K3, K8]
    have hZ00 := zpow_ne_zero j0 x0
    generalize (I.sin (d + e * x)) ^ j0 = Z00 at *
    have hZ10 := zpow_ne_zero j0 x1
    generalize (I.cos (d + e * x)) ^ j0 = Z10 at *
    have hZ11 := zpow_ne_zero j1 x1
    generalize (I.cos (d + e * x)) ^ j1 = Z11 at *
    have hZ12 := zpow_ne_zero (j1*j2) x1
    generalize (I.cos (d + e * x)) ^ (j1*j2) = Z12 at *
    have hZ20 := zpow_ne_zero j0 x2
    generalize (I.ext.fn "f" [d, e]) ^ j0 = Z20 at *
    have hZ21 := zpow_ne_zero (j1*j2) x2
    generalize (I.ext.fn "f" [d, e]) ^ (j1*j2) = Z21 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]
    field_simp
    first | done | ring1 | (clear * - q0 c0 s0 p0; grind) | grind
  have N6 : c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1)) ≠ 0 := by rw [b6]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x5)
  have y6_1 : ((I.cos (d + e * x)) ^ ((2 * j1) : ℤ)) ^ (j2 : ℤ) = ((I.cos (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y6_5 : ((a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x5]
    first | done | (congr 1; ring)
  have K6 : (c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) = (((I.cos (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ)) * (((a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j2 : ℤ)) b6) (by
      simp only [mul_zpow, one_zpow, y6_1, y6_5])
  have i6 : P.powDefined (c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1))) ((↑j2)) := by
    have := L.pow.int_defined (c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1))) (j2) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j2 : ℤ)) : 𝕜) = (↑j2) by push_cast; ring] at this
  have fi6 := L.alg.ne_zero _ _ i6
  have k6 : P.pow (c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1))) ((↑j2)) = (c + b * P.pow (I.cos (d + e * x)) (↑j1) + a * P.pow (I.cos (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) := by
    rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b1 : a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1)) = (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N1 : a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1)) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x5
  have y1_5 : ((a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x5]
    first | done | (congr 1; ring)
  have cs0 : I.sin (d + e * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k1, k6]
     try simp only [K6]
     have hX6 := zpow_ne_zero j2 x5
     generalize (a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1))) ^ j2 = X6 at *
     try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]
     try simp only [K0, K2, K3, K4, K5, K6, K8, K9]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (d + e * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x1
     generalize (I.cos (d + e * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j1 x1
     generalize (I.cos (d + e * x)) ^ j1 = X2 at *
     have hX3 := zpow_ne_zero (j1*j2) x1
     generalize (I.cos (d + e * x)) ^ (j1*j2) = X3 at *
     have hX4 := zpow_ne_zero j0 x2
     generalize (I.ext.fn "f" [d, e]) ^ j0 = X4 at *
     have hX5 := zpow_ne_zero (j1*j2) x2
     generalize (I.ext.fn "f" [d, e]) ^ (j1*j2) = X5 at *
     generalize hB1 : a + b * P.pow (I.fn .sec (d + e * x)) (↑j1) + c * P.pow (I.fn .sec (d + e * x)) (2 * (↑j1)) = B1 at *
     generalize hB2 : I.fn .sec (d + e * x) = B2 at *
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
       | (clear * - q0 cs0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 p0 cs0 hB0 hB1 hB2 n1 n2 n3; grind))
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

theorem rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.heads rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.heads], fun E _ => rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.heads rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.heads], fun E _ => rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.conditions rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.body rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.result
      rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.integrals rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  casesm* _ ∧ _
  obtain rfl : n2 = 2 * n := by assumption
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (↑j1) := by linear_combination hj1
  obtain ⟨j2, hj2⟩ : ∃ j : ℤ, p = ↑j := by assumption
  obtain rfl : p = (↑j2) := by linear_combination hj2
  have q0 := L.fn.sq (d + e * x)
  have s0 : I.sin (d + e * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (d + e * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (I.fn .cot (d + e * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.fn .cot (d + e * x)) ((2 * ↑j0 + 1)) = (I.fn .cot (d + e * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ((↑j2)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have k1 : P.pow (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ((↑j2)) = (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) := by
    rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h3 : P.powDefined (I.fn .csc (d + e * x)) ((↑j1)) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have k2 : P.pow (I.fn .csc (d + e * x)) ((↑j1)) = (I.fn .csc (d + e * x)) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h4 : P.powDefined (I.fn .csc (d + e * x)) (2 * (↑j1)) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have k3 : P.pow (I.fn .csc (d + e * x)) (2 * (↑j1)) = (I.fn .csc (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show (2 * (↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have c0 : I.cos (d + e * x) ≠ 0 := fun h => n1 (by rw [L.fn.cot_eq, h, zero_mul])
  have hb0 : I.ext.fn "f" [d, e] * (I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) = I.sin (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * (I.ext.fn "f" [d, e] ^ 2 * (I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ 2) = 1 + -1 * I.sin (d + e * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : I.ext.fn "f" [d, e] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x5 : a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1)) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b7 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N7 : I.sin (d + e * x) ≠ 0 := by rw [b7]; exact zpow_ne_zero _ x0
  have y7_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have i7 : P.powDefined (I.sin (d + e * x)) ((↑j1)) := by
    have := L.pow.int_defined (I.sin (d + e * x)) (j1) (by first | exact N7 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
  have fi7 := L.alg.ne_zero _ _ i7
  have k7 : P.pow (I.sin (d + e * x)) ((↑j1)) = (I.sin (d + e * x)) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b8 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N8 : I.sin (d + e * x) ≠ 0 := by rw [b8]; exact zpow_ne_zero _ x0
  have y8_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K8 : (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b8) (by
      simp only [mul_zpow, one_zpow, y8_0])
  have i8 : P.powDefined (I.sin (d + e * x)) (2 * (↑j1)) := by
    have := L.pow.int_defined (I.sin (d + e * x)) ((2 * j1)) (by first | exact N8 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j1) : ℤ)) : 𝕜) = 2 * (↑j1) by push_cast; ring] at this
  have fi8 := L.alg.ne_zero _ _ i8
  have k8 : P.pow (I.sin (d + e * x)) (2 * (↑j1)) = (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show (2 * (↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b4 : I.ext.fn "f" [d, e] = (I.ext.fn "f" [d, e]) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N4 : I.ext.fn "f" [d, e] ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x2
  have y4_2 : ((I.ext.fn "f" [d, e]) ^ (1 : ℤ)) ^ ((2 * j0 + 2 * j1 * j2) : ℤ) = ((I.ext.fn "f" [d, e]) ^ j0) ^ (2 : ℤ) * ((I.ext.fn "f" [d, e]) ^ (j1*j2)) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K4 : (I.ext.fn "f" [d, e]) ^ ((2 * j0 + 2 * j1 * j2) : ℤ) = (((I.ext.fn "f" [d, e]) ^ j0) ^ (2 : ℤ) * ((I.ext.fn "f" [d, e]) ^ (j1*j2)) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 2 * j1 * j2) : ℤ)) b4) (by
      simp only [mul_zpow, one_zpow, y4_2])
  have i4 : P.powDefined (I.ext.fn "f" [d, e]) ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) + -1) := by
    have := L.pow.int_defined (I.ext.fn "f" [d, e]) ((2 * j0 + 2 * j1 * j2)) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 2 * j1 * j2) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) + -1 by push_cast; ring] at this
  have fi4 := L.alg.ne_zero _ _ i4
  have k4 : P.pow (I.ext.fn "f" [d, e]) ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) + -1) = (I.ext.fn "f" [d, e]) ^ ((2 * j0 + 2 * j1 * j2) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) + -1 : 𝕜) = (((2 * j0 + 2 * j1 * j2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b0 : I.fn .cot (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) * (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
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
  have b2 : I.fn .csc (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N2 : I.fn .csc (d + e * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x0
  have y2_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ (j1 : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K2 : (I.fn .csc (d + e * x)) ^ (j1 : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0])
  have b3 : I.fn .csc (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N3 : I.fn .csc (d + e * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x0
  have y3_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K3 : (I.fn .csc (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_0])
  have b5 : 1 + -1 * I.sin (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N5 : 1 + -1 * I.sin (d + e * x) ^ 2 ≠ 0 := by rw [b5]; exact zpow_ne_zero _ x1
  have y5_1 : ((I.cos (d + e * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K5 : (1 + -1 * I.sin (d + e * x) ^ 2) ^ (j0 : ℤ) = (((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b5) (by
      simp only [mul_zpow, one_zpow, y5_1])
  have i5 : P.powDefined (1 + -1 * I.sin (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) := by
    have := L.pow.int_defined (1 + -1 * I.sin (d + e * x) ^ 2) (j0) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ by push_cast; ring] at this
  have fi5 := L.alg.ne_zero _ _ i5
  have k5 : P.pow (1 + -1 * I.sin (d + e * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) = (1 + -1 * I.sin (d + e * x) ^ 2) ^ (j0 : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b9 : I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹ = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.ext.fn "f" [d, e]) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N9 : I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹ ≠ 0 := by rw [b9]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x2)
  have y9_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 2 * j1 * j2 + 1) : ℤ) = (I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) * ((I.sin (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y9_2 : ((I.ext.fn "f" [d, e]) ^ (-1 : ℤ)) ^ ((2 * j0 + 2 * j1 * j2 + 1) : ℤ) = (I.ext.fn "f" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "f" [d, e]) ^ j0) ^ (-2 : ℤ) * ((I.ext.fn "f" [d, e]) ^ (j1*j2)) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K9 : (I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ ((2 * j0 + 2 * j1 * j2 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (1 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) * ((I.sin (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ)) * ((I.ext.fn "f" [d, e]) ^ (-1 : ℤ) * ((I.ext.fn "f" [d, e]) ^ j0) ^ (-2 : ℤ) * ((I.ext.fn "f" [d, e]) ^ (j1*j2)) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 2 * j1 * j2 + 1) : ℤ)) b9) (by
      simp only [mul_zpow, one_zpow, y9_0, y9_2])
  have i9 : P.powDefined (I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2)) := by
    have := L.pow.int_defined (I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * j0 + 2 * j1 * j2 + 1)) (by first | exact N9 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 2 * j1 * j2 + 1) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) by push_cast; ring] at this
  have fi9 := L.alg.ne_zero _ _ i9
  have k9 : P.pow (I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2)) = (I.sin (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ ((2 * j0 + 2 * j1 * j2 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) + 2 * (↑j1) * (↑j2) : 𝕜) = (((2 * j0 + 2 * j1 * j2 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b6 : c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1)) = (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) * (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ) := by
    have sp0 : (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    simp only [zpow_one, sp0, k2, k3, k7, k8]
    try simp only [K2, K3, K8]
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
    have hZ21 := zpow_ne_zero (j1*j2) x2
    generalize (I.ext.fn "f" [d, e]) ^ (j1*j2) = Z21 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]
    field_simp
    first | done | ring1 | (clear * - q0 c0 s0 p0; grind) | grind
  have N6 : c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1)) ≠ 0 := by rw [b6]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x5)
  have y6_0 : ((I.sin (d + e * x)) ^ ((2 * j1) : ℤ)) ^ (j2 : ℤ) = ((I.sin (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y6_5 : ((a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x5]
    first | done | (congr 1; ring)
  have K6 : (c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) = (((I.sin (d + e * x)) ^ (j1*j2)) ^ (2 : ℤ)) * (((a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j2 : ℤ)) b6) (by
      simp only [mul_zpow, one_zpow, y6_0, y6_5])
  have i6 : P.powDefined (c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1))) ((↑j2)) := by
    have := L.pow.int_defined (c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1))) (j2) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j2 : ℤ)) : 𝕜) = (↑j2) by push_cast; ring] at this
  have fi6 := L.alg.ne_zero _ _ i6
  have k6 : P.pow (c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1))) ((↑j2)) = (c + b * P.pow (I.sin (d + e * x)) (↑j1) + a * P.pow (I.sin (d + e * x)) (2 * (↑j1))) ^ (j2 : ℤ) := by
    rw [show ((↑j2) : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b1 : a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1)) = (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x2 x5; grind) | grind)
  have N1 : a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1)) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x5
  have y1_5 : ((a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ (1 : ℤ)) ^ (j2 : ℤ) = ((a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ j2) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x5]
    first | done | (congr 1; ring)
  have cs0 : I.cos (d + e * x) ≠ 0 := fun h => n1 (by simp only [L.fn.cot_eq, h, zero_mul, mul_zero])
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k1, k6]
     try simp only [K6]
     have hX6 := zpow_ne_zero j2 x5
     generalize (a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1))) ^ j2 = X6 at *
     try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]
     try simp only [K0, K2, K3, K4, K5, K6, K8, K9]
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
     have hX5 := zpow_ne_zero (j1*j2) x2
     generalize (I.ext.fn "f" [d, e]) ^ (j1*j2) = X5 at *
     generalize hB1 : a + b * P.pow (I.fn .csc (d + e * x)) (↑j1) + c * P.pow (I.fn .csc (d + e * x)) (2 * (↑j1)) = B1 at *
     generalize hB0 : I.fn .cot (d + e * x) = B0 at *
     generalize hB2 : I.fn .csc (d + e * x) = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     first
       | done
       | ring1
       | (clear * - q0 cs0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 p0 cs0 hB0 hB1 hB2 n1 n2 n3; grind))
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

theorem rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.heads rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.heads], fun E _ => rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.heads rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.heads], fun E _ => rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
