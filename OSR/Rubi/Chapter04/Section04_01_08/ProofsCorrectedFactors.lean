module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_08.StatedCorrectedFactors
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.1.8: corrected substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected.conditions rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected.body rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected.result
      rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected.integrals rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = (2 * ↑j1) := by linear_combination 2 * hj1
  obtain ⟨j2, hj2⟩ : ∃ j : ℤ, q * 2⁻¹ = ↑j := by assumption
  obtain rfl : q = (2 * ↑j2) := by linear_combination 2 * hj2
  obtain ⟨j3, hj3⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (↑j3) := by linear_combination hj3
  have q0 := L.fn.sq (d + e * x)
  have h1 : P.powDefined (I.sin (d + e * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.sin (d + e * x)) ((2 * ↑j0)) = (I.sin (d + e * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2)) ((↑j3)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have k1 : P.pow (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2)) ((↑j3)) = (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2)) ^ (j3 : ℤ) := by
    rw [show ((↑j3) : 𝕜) = ((j3 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h3 : P.powDefined (I.cos (d + e * x)) ((2 * ↑j1)) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have k2 : P.pow (I.cos (d + e * x)) ((2 * ↑j1)) = (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h4 : P.powDefined (I.sin (d + e * x)) ((2 * ↑j2)) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have k3 : P.pow (I.sin (d + e * x)) ((2 * ↑j2)) = (I.sin (d + e * x)) ^ ((2 * j2) : ℤ) := by
    rw [show ((2 * ↑j2) : 𝕜) = (((2 * j2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have hb0 : I.ext.fn "f" [d, e] * (I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) = I.fn .cot (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + I.ext.fn "f" [d, e] ^ 2 * (I.fn .cot (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ 2 = 1 + I.fn .cot (d + e * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have ss0 : I.sin (d + e * x) ≠ 0 := n1
  have t1 : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (-2 : ℤ) := by
    rw [L.fn.cot_eq, zpow_neg, zpow_ofNat]
    field_simp
    linear_combination q0
  have g1 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ ss0) rfl
  have bX : c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) =
      (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2)) * ((I.sin (d + e * x)) ^ j2) ^ (-2 : ℤ) := by
    have z1 : P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) * ((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
      rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int, L.fn.cot_eq, mul_zpow, inv_zpow,
        ← zpow_neg]
      simp only [← zpow_mul]
      congr 2 <;> ring
    have z2 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) * ((I.sin (d + e * x)) ^ j2) ^ (-2 : ℤ) := by
      rw [show ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹) : 𝕜) = (((-j1 + j2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int, t1]
      simp only [← zpow_mul, ← zpow_add₀ ss0]
      congr 1
      ring
    have z3 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) = ((I.sin (d + e * x)) ^ j2) ^ (-2 : ℤ) := by
      rw [show ((2 * ↑j2) * 2⁻¹ : 𝕜) = (j2 : 𝕜) by ring, L.pow.pow_int, t1]
      simp only [← zpow_mul]
      congr 1
      ring
    have z4 : (I.sin (d + e * x)) ^ (2 * j2) = ((I.sin (d + e * x)) ^ j2) ^ (2 : ℤ) := by
      simp only [← zpow_mul]
      congr 1
      ring
    have z5 : (I.cos (d + e * x)) ^ (2 * j1) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) := by
      simp only [← zpow_mul]
      congr 1
      ring
    rw [z1, z2, z3, k2, k3, z4, z5]
    have w1 := zpow_ne_zero j1 ss0
    have w2 := zpow_ne_zero j2 ss0
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    ring
  have x3 : c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) ≠ 0 := by
    rw [bX]
    exact mul_ne_zero n2 (zpow_ne_zero _ (zpow_ne_zero _ ss0))
  have hX4 : (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ j3 =
      (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2)) ^ j3 * ((I.sin (d + e * x)) ^ (j2 * j3)) ^ (-2 : ℤ) := by
    rw [bX, mul_zpow]
    simp only [← zpow_mul]
    congr 2
    ring
  have b0 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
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
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N2 : I.cos (d + e * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x1
  have y2_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K2 : (I.cos (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_1])
  have b3 : I.sin (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N3 : I.sin (d + e * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x0
  have y3_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j2) : ℤ) = ((I.sin (d + e * x)) ^ j2) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K3 : (I.sin (d + e * x)) ^ ((2 * j2) : ℤ) = (((I.sin (d + e * x)) ^ j2) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j2) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_0])
  have b5 : I.fn .cot (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) * (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N5 : I.fn .cot (d + e * x) ≠ 0 := by rw [b5]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y5_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y5_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K5 : (I.fn .cot (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (-2 : ℤ)) * (((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b5) (by
      simp only [mul_zpow, one_zpow, y5_0, y5_1])
  have i5 : P.powDefined (I.fn .cot (d + e * x)) ((2 * ↑j1)) := by
    have := L.pow.int_defined (I.fn .cot (d + e * x)) ((2 * j1)) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j1) : ℤ)) : 𝕜) = (2 * ↑j1) by push_cast; ring] at this
  have fi5 := L.alg.ne_zero _ _ i5
  have k5 : P.pow (I.fn .cot (d + e * x)) ((2 * ↑j1)) = (I.fn .cot (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b6 : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (-2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N6 : 1 + I.fn .cot (d + e * x) ^ 2 ≠ 0 := by rw [b6]; exact zpow_ne_zero _ x0
  have y6_0 : ((I.sin (d + e * x)) ^ (-2 : ℤ)) ^ ((-j1 + j2) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) * ((I.sin (d + e * x)) ^ j2) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K6 : (1 + I.fn .cot (d + e * x) ^ 2) ^ ((-j1 + j2) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) * ((I.sin (d + e * x)) ^ j2) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-j1 + j2) : ℤ)) b6) (by
      simp only [mul_zpow, one_zpow, y6_0])
  have i6 : P.powDefined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) := by
    have := L.pow.int_defined (1 + I.fn .cot (d + e * x) ^ 2) ((-j1 + j2)) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((-j1 + j2) : ℤ)) : 𝕜) = (2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹) by push_cast; ring] at this
  have fi6 := L.alg.ne_zero _ _ i6
  have k6 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) = (1 + I.fn .cot (d + e * x) ^ 2) ^ ((-j1 + j2) : ℤ) := by
    rw [show ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹) : 𝕜) = (((-j1 + j2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b7 : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (-2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N7 : 1 + I.fn .cot (d + e * x) ^ 2 ≠ 0 := by rw [b7]; exact zpow_ne_zero _ x0
  have y7_0 : ((I.sin (d + e * x)) ^ (-2 : ℤ)) ^ (j2 : ℤ) = ((I.sin (d + e * x)) ^ j2) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K7 : (1 + I.fn .cot (d + e * x) ^ 2) ^ (j2 : ℤ) = (((I.sin (d + e * x)) ^ j2) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j2 : ℤ)) b7) (by
      simp only [mul_zpow, one_zpow, y7_0])
  have i7 : P.powDefined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) := by
    have := L.pow.int_defined (1 + I.fn .cot (d + e * x) ^ 2) (j2) (by first | exact N7 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j2 : ℤ)) : 𝕜) = (2 * ↑j2) * 2⁻¹ by push_cast; ring] at this
  have fi7 := L.alg.ne_zero _ _ i7
  have k7 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) = (1 + I.fn .cot (d + e * x) ^ 2) ^ (j2 : ℤ) := by
    rw [show ((2 * ↑j2) * 2⁻¹ : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b8 : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x)) ^ (-2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N8 : 1 + I.fn .cot (d + e * x) ^ 2 ≠ 0 := by rw [b8]; exact zpow_ne_zero _ x0
  have y8_0 : ((I.sin (d + e * x)) ^ (-2 : ℤ)) ^ ((j0 + j2 * j3 + 1) : ℤ) = (I.sin (d + e * x)) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ (j2*j3)) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K8 : (1 + I.fn .cot (d + e * x) ^ 2) ^ ((j0 + j2 * j3 + 1) : ℤ) = ((I.sin (d + e * x)) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.sin (d + e * x)) ^ (j2*j3)) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 + j2 * j3 + 1) : ℤ)) b8) (by
      simp only [mul_zpow, one_zpow, y8_0])
  have i8 : P.powDefined (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (↑j3) * (2 * ↑j2) * 2⁻¹ + 1) := by
    have := L.pow.int_defined (1 + I.fn .cot (d + e * x) ^ 2) ((j0 + j2 * j3 + 1)) (by first | exact N8 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((j0 + j2 * j3 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) * 2⁻¹ + (↑j3) * (2 * ↑j2) * 2⁻¹ + 1 by push_cast; ring] at this
  have fi8 := L.alg.ne_zero _ _ i8
  have k8 : P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (↑j3) * (2 * ↑j2) * 2⁻¹ + 1) = (1 + I.fn .cot (d + e * x) ^ 2) ^ ((j0 + j2 * j3 + 1) : ℤ) := by
    rw [show ((2 * ↑j0) * 2⁻¹ + (↑j3) * (2 * ↑j2) * 2⁻¹ + 1 : 𝕜) = (((j0 + j2 * j3 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b1 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2) = (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N1 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x2
  have y1_2 : ((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2)) ^ (1 : ℤ)) ^ (j3 : ℤ) = ((a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2)) ^ j3) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have b4 : c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) = (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N4 : c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x3
  have y4_3 : ((c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ (1 : ℤ)) ^ (j3 : ℤ) = ((c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ j3) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have i4 : P.powDefined (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ((↑j3)) := by
    have := L.pow.int_defined (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) (j3) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j3 : ℤ)) : 𝕜) = (↑j3) by push_cast; ring] at this
  have fi4 := L.alg.ne_zero _ _ i4
  have k4 : P.pow (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ((↑j3)) = (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ (j3 : ℤ) := by
    rw [show ((↑j3) : 𝕜) = ((j3 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k1, k4, hX4]
     try simp only []
     have hX5 := zpow_ne_zero j3 x2
     generalize (a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2)) ^ j3 = X5 at *
     have hX6 := zpow_ne_zero j3 x3
     generalize (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j1) * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.fn .cot (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ j3 = X6 at *
     try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8]
     try simp only [K0, K2, K3, K5, K6, K7, K8]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (d + e * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j2 x0
     generalize (I.sin (d + e * x)) ^ j2 = X1 at *
     have hX2 := zpow_ne_zero j1 x0
     generalize (I.sin (d + e * x)) ^ j1 = X2 at *
     have hX3 := zpow_ne_zero (j2*j3) x0
     generalize (I.sin (d + e * x)) ^ (j2*j3) = X3 at *
     have hX4 := zpow_ne_zero j1 x1
     generalize (I.cos (d + e * x)) ^ j1 = X4 at *
     generalize hB1 : a + b * P.pow (I.cos (d + e * x)) (2 * ↑j1) + c * P.pow (I.sin (d + e * x)) (2 * ↑j2) = B1 at *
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
       | (clear * - q0 p0 hB0 hB1 hB2 n1 n2 n3; grind))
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

theorem rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected.heads rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected.heads], fun E _ => rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected.heads rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected.heads], fun E _ => rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected.conditions rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected.body rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected.result
      rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected.integrals rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = (2 * ↑j1) := by linear_combination 2 * hj1
  obtain ⟨j2, hj2⟩ : ∃ j : ℤ, q * 2⁻¹ = ↑j := by assumption
  obtain rfl : q = (2 * ↑j2) := by linear_combination 2 * hj2
  obtain ⟨j3, hj3⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (↑j3) := by linear_combination hj3
  have q0 := L.fn.sq (d + e * x)
  have h1 : P.powDefined (I.cos (d + e * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.cos (d + e * x)) ((2 * ↑j0)) = (I.cos (d + e * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2)) ((↑j3)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have k1 : P.pow (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2)) ((↑j3)) = (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2)) ^ (j3 : ℤ) := by
    rw [show ((↑j3) : 𝕜) = ((j3 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h3 : P.powDefined (I.sin (d + e * x)) ((2 * ↑j1)) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have k2 : P.pow (I.sin (d + e * x)) ((2 * ↑j1)) = (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h4 : P.powDefined (I.cos (d + e * x)) ((2 * ↑j2)) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have k3 : P.pow (I.cos (d + e * x)) ((2 * ↑j2)) = (I.cos (d + e * x)) ^ ((2 * j2) : ℤ) := by
    rw [show ((2 * ↑j2) : 𝕜) = (((2 * j2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have hb0 : I.ext.fn "f" [d, e] * (I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) = I.tan (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + I.ext.fn "f" [d, e] ^ 2 * (I.tan (d + e * x) * (I.ext.fn "f" [d, e])⁻¹) ^ 2 = 1 + I.tan (d + e * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have ss0 : I.cos (d + e * x) ≠ 0 := n1
  have t1 : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (-2 : ℤ) := by
    rw [L.fn.tan_eq, zpow_neg, zpow_ofNat]
    field_simp
    linear_combination q0
  have g1 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ ss0) rfl
  have bX : c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) =
      (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2)) * ((I.cos (d + e * x)) ^ j2) ^ (-2 : ℤ) := by
    have z1 : P.pow (I.tan (d + e * x)) (2 * ↑j1) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) * ((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
      rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int, L.fn.tan_eq, mul_zpow, inv_zpow,
        ← zpow_neg]
      simp only [← zpow_mul]
      congr 2 <;> ring
    have z2 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) * ((I.cos (d + e * x)) ^ j2) ^ (-2 : ℤ) := by
      rw [show ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹) : 𝕜) = (((-j1 + j2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int, t1]
      simp only [← zpow_mul, ← zpow_add₀ ss0]
      congr 1
      ring
    have z3 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) = ((I.cos (d + e * x)) ^ j2) ^ (-2 : ℤ) := by
      rw [show ((2 * ↑j2) * 2⁻¹ : 𝕜) = (j2 : 𝕜) by ring, L.pow.pow_int, t1]
      simp only [← zpow_mul]
      congr 1
      ring
    have z4 : (I.cos (d + e * x)) ^ (2 * j2) = ((I.cos (d + e * x)) ^ j2) ^ (2 : ℤ) := by
      simp only [← zpow_mul]
      congr 1
      ring
    have z5 : (I.sin (d + e * x)) ^ (2 * j1) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) := by
      simp only [← zpow_mul]
      congr 1
      ring
    rw [z1, z2, z3, k2, k3, z4, z5]
    have w1 := zpow_ne_zero j1 ss0
    have w2 := zpow_ne_zero j2 ss0
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    ring
  have x3 : c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) ≠ 0 := by
    rw [bX]
    exact mul_ne_zero n2 (zpow_ne_zero _ (zpow_ne_zero _ ss0))
  have hX4 : (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ j3 =
      (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2)) ^ j3 * ((I.cos (d + e * x)) ^ (j2 * j3)) ^ (-2 : ℤ) := by
    rw [bX, mul_zpow]
    simp only [← zpow_mul]
    congr 2
    ring
  have b0 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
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
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N2 : I.sin (d + e * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x0
  have y2_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K2 : (I.sin (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0])
  have b3 : I.cos (d + e * x) = (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N3 : I.cos (d + e * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x1
  have y3_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j2) : ℤ) = ((I.cos (d + e * x)) ^ j2) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K3 : (I.cos (d + e * x)) ^ ((2 * j2) : ℤ) = (((I.cos (d + e * x)) ^ j2) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j2) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_1])
  have b5 : I.tan (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N5 : I.tan (d + e * x) ≠ 0 := by rw [b5]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y5_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y5_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j1) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K5 : (I.tan (d + e * x)) ^ ((2 * j1) : ℤ) = (((I.sin (d + e * x)) ^ j1) ^ (2 : ℤ)) * (((I.cos (d + e * x)) ^ j1) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j1) : ℤ)) b5) (by
      simp only [mul_zpow, one_zpow, y5_0, y5_1])
  have i5 : P.powDefined (I.tan (d + e * x)) ((2 * ↑j1)) := by
    have := L.pow.int_defined (I.tan (d + e * x)) ((2 * j1)) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j1) : ℤ)) : 𝕜) = (2 * ↑j1) by push_cast; ring] at this
  have fi5 := L.alg.ne_zero _ _ i5
  have k5 : P.pow (I.tan (d + e * x)) ((2 * ↑j1)) = (I.tan (d + e * x)) ^ ((2 * j1) : ℤ) := by
    rw [show ((2 * ↑j1) : 𝕜) = (((2 * j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b6 : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (-2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N6 : 1 + I.tan (d + e * x) ^ 2 ≠ 0 := by rw [b6]; exact zpow_ne_zero _ x1
  have y6_1 : ((I.cos (d + e * x)) ^ (-2 : ℤ)) ^ ((-j1 + j2) : ℤ) = ((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) * ((I.cos (d + e * x)) ^ j2) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K6 : (1 + I.tan (d + e * x) ^ 2) ^ ((-j1 + j2) : ℤ) = (((I.cos (d + e * x)) ^ j1) ^ (2 : ℤ) * ((I.cos (d + e * x)) ^ j2) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-j1 + j2) : ℤ)) b6) (by
      simp only [mul_zpow, one_zpow, y6_1])
  have i6 : P.powDefined (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) := by
    have := L.pow.int_defined (1 + I.tan (d + e * x) ^ 2) ((-j1 + j2)) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((-j1 + j2) : ℤ)) : 𝕜) = (2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹) by push_cast; ring] at this
  have fi6 := L.alg.ne_zero _ _ i6
  have k6 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) = (1 + I.tan (d + e * x) ^ 2) ^ ((-j1 + j2) : ℤ) := by
    rw [show ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹) : 𝕜) = (((-j1 + j2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b7 : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (-2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N7 : 1 + I.tan (d + e * x) ^ 2 ≠ 0 := by rw [b7]; exact zpow_ne_zero _ x1
  have y7_1 : ((I.cos (d + e * x)) ^ (-2 : ℤ)) ^ (j2 : ℤ) = ((I.cos (d + e * x)) ^ j2) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K7 : (1 + I.tan (d + e * x) ^ 2) ^ (j2 : ℤ) = (((I.cos (d + e * x)) ^ j2) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j2 : ℤ)) b7) (by
      simp only [mul_zpow, one_zpow, y7_1])
  have i7 : P.powDefined (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) := by
    have := L.pow.int_defined (1 + I.tan (d + e * x) ^ 2) (j2) (by first | exact N7 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j2 : ℤ)) : 𝕜) = (2 * ↑j2) * 2⁻¹ by push_cast; ring] at this
  have fi7 := L.alg.ne_zero _ _ i7
  have k7 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) = (1 + I.tan (d + e * x) ^ 2) ^ (j2 : ℤ) := by
    rw [show ((2 * ↑j2) * 2⁻¹ : 𝕜) = ((j2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b8 : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x)) ^ (-2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N8 : 1 + I.tan (d + e * x) ^ 2 ≠ 0 := by rw [b8]; exact zpow_ne_zero _ x1
  have y8_1 : ((I.cos (d + e * x)) ^ (-2 : ℤ)) ^ ((j0 + j2 * j3 + 1) : ℤ) = (I.cos (d + e * x)) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ (j2*j3)) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K8 : (1 + I.tan (d + e * x) ^ 2) ^ ((j0 + j2 * j3 + 1) : ℤ) = ((I.cos (d + e * x)) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) * ((I.cos (d + e * x)) ^ (j2*j3)) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 + j2 * j3 + 1) : ℤ)) b8) (by
      simp only [mul_zpow, one_zpow, y8_1])
  have i8 : P.powDefined (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (↑j3) * (2 * ↑j2) * 2⁻¹ + 1) := by
    have := L.pow.int_defined (1 + I.tan (d + e * x) ^ 2) ((j0 + j2 * j3 + 1)) (by first | exact N8 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((j0 + j2 * j3 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) * 2⁻¹ + (↑j3) * (2 * ↑j2) * 2⁻¹ + 1 by push_cast; ring] at this
  have fi8 := L.alg.ne_zero _ _ i8
  have k8 : P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j0) * 2⁻¹ + (↑j3) * (2 * ↑j2) * 2⁻¹ + 1) = (1 + I.tan (d + e * x) ^ 2) ^ ((j0 + j2 * j3 + 1) : ℤ) := by
    rw [show ((2 * ↑j0) * 2⁻¹ + (↑j3) * (2 * ↑j2) * 2⁻¹ + 1 : 𝕜) = (((j0 + j2 * j3 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b1 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2) = (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N1 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x2
  have y1_2 : ((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2)) ^ (1 : ℤ)) ^ (j3 : ℤ) = ((a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2)) ^ j3) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have b4 : c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) = (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x1 x2 x3; grind) | grind)
  have N4 : c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹) ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x3
  have y4_3 : ((c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ (1 : ℤ)) ^ (j3 : ℤ) = ((c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ j3) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have i4 : P.powDefined (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ((↑j3)) := by
    have := L.pow.int_defined (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) (j3) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j3 : ℤ)) : 𝕜) = (↑j3) by push_cast; ring] at this
  have fi4 := L.alg.ne_zero _ _ i4
  have k4 : P.pow (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ((↑j3)) = (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ (j3 : ℤ) := by
    rw [show ((↑j3) : 𝕜) = ((j3 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k1, k4, hX4]
     try simp only []
     have hX5 := zpow_ne_zero j3 x2
     generalize (a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2)) ^ j3 = X5 at *
     have hX6 := zpow_ne_zero j3 x3
     generalize (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j1) * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹ + -1 * ((2 * ↑j1) * 2⁻¹)) + a * P.pow (1 + I.tan (d + e * x) ^ 2) ((2 * ↑j2) * 2⁻¹)) ^ j3 = X6 at *
     try simp only [k0, k1, k2, k3, k4, k5, k6, k7, k8]
     try simp only [K0, K2, K3, K5, K6, K7, K8]
     have hX0 := zpow_ne_zero j1 x0
     generalize (I.sin (d + e * x)) ^ j1 = X0 at *
     have hX1 := zpow_ne_zero j0 x1
     generalize (I.cos (d + e * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j2 x1
     generalize (I.cos (d + e * x)) ^ j2 = X2 at *
     have hX3 := zpow_ne_zero j1 x1
     generalize (I.cos (d + e * x)) ^ j1 = X3 at *
     have hX4 := zpow_ne_zero (j2*j3) x1
     generalize (I.cos (d + e * x)) ^ (j2*j3) = X4 at *
     generalize hB1 : a + b * P.pow (I.sin (d + e * x)) (2 * ↑j1) + c * P.pow (I.cos (d + e * x)) (2 * ↑j2) = B1 at *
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
       | (clear * - q0 p0 hB0 hB1 hB2 n1 n2 n3; grind))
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

theorem rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected.heads rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected.heads], fun E _ => rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected.heads rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected.heads], fun E _ => rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
