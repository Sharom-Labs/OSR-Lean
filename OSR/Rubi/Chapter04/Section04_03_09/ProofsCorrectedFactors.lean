module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedCorrectedFactors
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.3.9: corrected substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected.conditions rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected.body rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected.result
      rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected.integrals rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  casesm* _ ∧ _
  obtain rfl : n2 = 2 * n := by assumption
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = (2 * ↑j0) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, p = ↑j := by assumption
  obtain rfl : p = (↑j1) := by linear_combination hj1
  have q0 := L.fn.sq (d + e * x)
  have s0 : I.sin (d + e * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (d + e * x))
  have c0 : I.cos (d + e * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (d + e * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (I.fn .cot (d + e * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ((↑j1)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have k0 : P.pow (a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ((↑j1)) = (a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h3 : P.powDefined (I.tan (d + e * x)) ((2 * ↑j0)) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have k1 : P.pow (I.tan (d + e * x)) ((2 * ↑j0)) = (I.tan (d + e * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h4 : P.powDefined (I.tan (d + e * x)) (2 * (2 * ↑j0)) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have k2 : P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0)) = (I.tan (d + e * x)) ^ ((4 * j0) : ℤ) := by
    rw [show (2 * (2 * ↑j0) : 𝕜) = (((4 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have s0 : I.sin (d + e * x) ≠ 0 := fun h => n4 (by rw [L.fn.tan_eq, h, zero_mul])
  have c0 : I.cos (d + e * x) ≠ 0 := fun h => n1 (by rw [L.fn.cot_eq, h, zero_mul])
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-4 * j0 * j1) (m + -1 * 2 * (2 * ↑j0) * (↑j1)) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have hb0 : I.ext.fn "g" [d, e] * (I.fn .cot (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) = I.fn .cot (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x4 : a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0)) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b1 : I.tan (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N1 : I.tan (d + e * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y1_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y1_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K1 : (I.tan (d + e * x)) ^ ((2 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) * (((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_0, y1_1])
  have b2 : I.tan (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N2 : I.tan (d + e * x) ≠ 0 := by rw [b2]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y2_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((4 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y2_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((4 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (-4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K2 : (I.tan (d + e * x)) ^ ((4 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (4 : ℤ)) * (((I.cos (d + e * x)) ^ j0) ^ (-4 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((4 * j0) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0, y2_1])
  have b4 : I.fn .cot (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) * (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N4 : I.fn .cot (d + e * x) ≠ 0 := by rw [b4]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y4_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y4_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K4 : (I.fn .cot (d + e * x)) ^ ((2 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ)) * (((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b4) (by
      simp only [mul_zpow, one_zpow, y4_0, y4_1])
  have i4 : P.powDefined (I.fn .cot (d + e * x)) ((2 * ↑j0)) := by
    have := L.pow.int_defined (I.fn .cot (d + e * x)) ((2 * j0)) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0) : ℤ)) : 𝕜) = (2 * ↑j0) by push_cast; ring] at this
  have fi4 := L.alg.ne_zero _ _ i4
  have k4 : P.pow (I.fn .cot (d + e * x)) ((2 * ↑j0)) = (I.fn .cot (d + e * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b5 : I.fn .cot (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) * (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N5 : I.fn .cot (d + e * x) ≠ 0 := by rw [b5]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y5_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((4 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (-4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y5_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((4 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K5 : (I.fn .cot (d + e * x)) ^ ((4 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (-4 : ℤ)) * (((I.cos (d + e * x)) ^ j0) ^ (4 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((4 * j0) : ℤ)) b5) (by
      simp only [mul_zpow, one_zpow, y5_0, y5_1])
  have i5 : P.powDefined (I.fn .cot (d + e * x)) (2 * (2 * ↑j0)) := by
    have := L.pow.int_defined (I.fn .cot (d + e * x)) ((4 * j0)) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((4 * j0) : ℤ)) : 𝕜) = 2 * (2 * ↑j0) by push_cast; ring] at this
  have fi5 := L.alg.ne_zero _ _ i5
  have k5 : P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0)) = (I.fn .cot (d + e * x)) ^ ((4 * j0) : ℤ) := by
    rw [show (2 * (2 * ↑j0) : 𝕜) = (((4 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b6 : I.fn .cot (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) * (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N6 : I.fn .cot (d + e * x) ≠ 0 := by rw [b6]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y6_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((-4 * j0 * j1) : ℤ) = ((I.sin (d + e * x)) ^ (j0*j1)) ^ (4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y6_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((-4 * j0 * j1) : ℤ) = ((I.cos (d + e * x)) ^ (j0*j1)) ^ (-4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K6 : (I.fn .cot (d + e * x)) ^ ((-4 * j0 * j1) : ℤ) = (((I.sin (d + e * x)) ^ (j0*j1)) ^ (4 : ℤ)) * (((I.cos (d + e * x)) ^ (j0*j1)) ^ (-4 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-4 * j0 * j1) : ℤ)) b6) (by
      simp only [mul_zpow, one_zpow, y6_0, y6_1])
  have b0 : a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0)) = (a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N0 : a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0)) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x4
  have y0_4 : ((a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have b3 : c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + a * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0)) = (I.sin (d + e * x)) ^ ((-4 * j0) : ℤ) * (I.cos (d + e * x)) ^ ((4 * j0) : ℤ) * (a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ (1 : ℤ) := by
    have sp0 : (I.sin (d + e * x)) ^ ((-4 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have sp1 : (I.cos (d + e * x)) ^ ((4 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    simp only [zpow_one, sp0, sp1, k1, k2, k4, k5]
    try simp only [K1, K2, K4, K5, K6]
    have hZ00 := zpow_ne_zero j0 x0
    generalize (I.sin (d + e * x)) ^ j0 = Z00 at *
    have hZ01 := zpow_ne_zero (j0*j1) x0
    generalize (I.sin (d + e * x)) ^ (j0*j1) = Z01 at *
    have hZ10 := zpow_ne_zero j0 x1
    generalize (I.cos (d + e * x)) ^ j0 = Z10 at *
    have hZ11 := zpow_ne_zero (j0*j1) x1
    generalize (I.cos (d + e * x)) ^ (j0*j1) = Z11 at *
    have hZ40 := zpow_ne_zero j1 x4
    generalize (a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ j1 = Z40 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]
    field_simp
    first | done | ring1 | (clear * - q0 c0 s0 p0; grind) | grind
  have N3 : c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + a * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0)) ≠ 0 := by rw [b3]; exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)) (zpow_ne_zero _ x4)
  have y3_0 : ((I.sin (d + e * x)) ^ ((-4 * j0) : ℤ)) ^ (j1 : ℤ) = ((I.sin (d + e * x)) ^ (j0*j1)) ^ (-4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y3_1 : ((I.cos (d + e * x)) ^ ((4 * j0) : ℤ)) ^ (j1 : ℤ) = ((I.cos (d + e * x)) ^ (j0*j1)) ^ (4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y3_4 : ((a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have K3 : (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + a * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ (j1 : ℤ) = (((I.sin (d + e * x)) ^ (j0*j1)) ^ (-4 : ℤ)) * (((I.cos (d + e * x)) ^ (j0*j1)) ^ (4 : ℤ)) * (((a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ j1) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_0, y3_1, y3_4])
  have i3 : P.powDefined (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + a * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ((↑j1)) := by
    have := L.pow.int_defined (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + a * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) (j1) (by first | exact N3 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
  have fi3 := L.alg.ne_zero _ _ i3
  have k3 : P.pow (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + a * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ((↑j1)) = (c + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + a * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cs0 : I.cos (d + e * x) ≠ 0 := fun h => n1 (by simp only [L.fn.cot_eq, h, zero_mul, mul_zero])
  have cs1 : I.sin (d + e * x) ≠ 0 := fun h => n3 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have g0 : I.ext.fn "g" [d, e] ≠ 0 := by assumption
  have oz : ¬1 + I.ext.fn "g" [d, e] ^ 2 * (I.fn .cot (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ 2 = 0 := by
    rw [show 1 + I.ext.fn "g" [d, e] ^ 2 * (I.fn .cot (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ 2 = (I.sin (d + e * x) ^ 2)⁻¹ by
      rw [L.fn.cot_eq]; field_simp; linear_combination q0]
    exact inv_ne_zero (pow_ne_zero 2 s0)
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [k0, k3]
     try simp only [K3]
     have hX4 := zpow_ne_zero j1 x4
     generalize (a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ j1 = X4 at *
     try simp only [k0, k1, k2, k3, k4, k5]
     try simp only [K1, K2, K3, K4, K5, K6]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (d + e * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero (j0*j1) x0
     generalize (I.sin (d + e * x)) ^ (j0*j1) = X1 at *
     have hX2 := zpow_ne_zero j0 x1
     generalize (I.cos (d + e * x)) ^ j0 = X2 at *
     have hX3 := zpow_ne_zero (j0*j1) x1
     generalize (I.cos (d + e * x)) ^ (j0*j1) = X3 at *
     generalize P.pow (I.fn .cot (d + e * x)) (m) = Q0 at *
     generalize hB1 : a + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + c * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0)) = B1 at *
     generalize hB0 : I.fn .cot (d + e * x) = B0 at *
     generalize hB2 : I.tan (d + e * x) = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     first
       | done
       | ring1
       | (clear * - q0 cs0 cs1 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 p0 cs0 cs1 hB0 hB1 hB2 n1 n2 n3; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [k0, k1, k2, k3, k4, k5]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected.heads rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected.heads], fun E _ => rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected.heads rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected.heads], fun E _ => rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected.conditions rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected.body rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected.result
      rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected.integrals rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  casesm* _ ∧ _
  obtain rfl : n2 = 2 * n := by assumption
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = (2 * ↑j0) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, p = ↑j := by assumption
  obtain rfl : p = (↑j1) := by linear_combination hj1
  have q0 := L.fn.sq (d + e * x)
  have s0 : I.sin (d + e * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (d + e * x))
  have c0 : I.cos (d + e * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (d + e * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (I.tan (d + e * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ((↑j1)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have k0 : P.pow (a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ((↑j1)) = (a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h3 : P.powDefined (I.fn .cot (d + e * x)) ((2 * ↑j0)) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have k1 : P.pow (I.fn .cot (d + e * x)) ((2 * ↑j0)) = (I.fn .cot (d + e * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h4 : P.powDefined (I.fn .cot (d + e * x)) (2 * (2 * ↑j0)) := by assumption
  have n4 := L.pow.ne_zero _ _ h4
  have k2 : P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0)) = (I.fn .cot (d + e * x)) ^ ((4 * j0) : ℤ) := by
    rw [show (2 * (2 * ↑j0) : 𝕜) = (((4 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have s0 : I.sin (d + e * x) ≠ 0 := fun h => n1 (by rw [L.fn.tan_eq, h, zero_mul])
  have c0 : I.cos (d + e * x) ≠ 0 := fun h => n4 (by rw [L.fn.cot_eq, h, zero_mul])
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-4 * j0 * j1) (m + -1 * 2 * (2 * ↑j0) * (↑j1)) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have hb0 : I.ext.fn "g" [d, e] * (I.tan (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) = I.tan (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬e = 0 := by first | assumption | grind
  have x0 : I.sin (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (d + e * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x4 : a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0)) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b4 : I.tan (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N4 : I.tan (d + e * x) ≠ 0 := by rw [b4]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y4_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y4_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K4 : (I.tan (d + e * x)) ^ ((2 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (2 : ℤ)) * (((I.cos (d + e * x)) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b4) (by
      simp only [mul_zpow, one_zpow, y4_0, y4_1])
  have i4 : P.powDefined (I.tan (d + e * x)) ((2 * ↑j0)) := by
    have := L.pow.int_defined (I.tan (d + e * x)) ((2 * j0)) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0) : ℤ)) : 𝕜) = (2 * ↑j0) by push_cast; ring] at this
  have fi4 := L.alg.ne_zero _ _ i4
  have k4 : P.pow (I.tan (d + e * x)) ((2 * ↑j0)) = (I.tan (d + e * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b5 : I.tan (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N5 : I.tan (d + e * x) ≠ 0 := by rw [b5]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y5_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((4 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y5_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((4 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (-4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K5 : (I.tan (d + e * x)) ^ ((4 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (4 : ℤ)) * (((I.cos (d + e * x)) ^ j0) ^ (-4 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((4 * j0) : ℤ)) b5) (by
      simp only [mul_zpow, one_zpow, y5_0, y5_1])
  have i5 : P.powDefined (I.tan (d + e * x)) (2 * (2 * ↑j0)) := by
    have := L.pow.int_defined (I.tan (d + e * x)) ((4 * j0)) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((4 * j0) : ℤ)) : 𝕜) = 2 * (2 * ↑j0) by push_cast; ring] at this
  have fi5 := L.alg.ne_zero _ _ i5
  have k5 : P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0)) = (I.tan (d + e * x)) ^ ((4 * j0) : ℤ) := by
    rw [show (2 * (2 * ↑j0) : 𝕜) = (((4 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b6 : I.tan (d + e * x) = (I.sin (d + e * x)) ^ (1 : ℤ) * (I.cos (d + e * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N6 : I.tan (d + e * x) ≠ 0 := by rw [b6]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y6_0 : ((I.sin (d + e * x)) ^ (1 : ℤ)) ^ ((-4 * j0 * j1) : ℤ) = ((I.sin (d + e * x)) ^ (j0*j1)) ^ (-4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y6_1 : ((I.cos (d + e * x)) ^ (-1 : ℤ)) ^ ((-4 * j0 * j1) : ℤ) = ((I.cos (d + e * x)) ^ (j0*j1)) ^ (4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K6 : (I.tan (d + e * x)) ^ ((-4 * j0 * j1) : ℤ) = (((I.sin (d + e * x)) ^ (j0*j1)) ^ (-4 : ℤ)) * (((I.cos (d + e * x)) ^ (j0*j1)) ^ (4 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-4 * j0 * j1) : ℤ)) b6) (by
      simp only [mul_zpow, one_zpow, y6_0, y6_1])
  have b1 : I.fn .cot (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) * (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N1 : I.fn .cot (d + e * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y1_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y1_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K1 : (I.fn .cot (d + e * x)) ^ ((2 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (-2 : ℤ)) * (((I.cos (d + e * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_0, y1_1])
  have b2 : I.fn .cot (d + e * x) = (I.sin (d + e * x)) ^ (-1 : ℤ) * (I.cos (d + e * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N2 : I.fn .cot (d + e * x) ≠ 0 := by rw [b2]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y2_0 : ((I.sin (d + e * x)) ^ (-1 : ℤ)) ^ ((4 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (-4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y2_1 : ((I.cos (d + e * x)) ^ (1 : ℤ)) ^ ((4 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K2 : (I.fn .cot (d + e * x)) ^ ((4 * j0) : ℤ) = (((I.sin (d + e * x)) ^ j0) ^ (-4 : ℤ)) * (((I.cos (d + e * x)) ^ j0) ^ (4 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((4 * j0) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0, y2_1])
  have b3 : c + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + a * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0)) = (I.sin (d + e * x)) ^ ((4 * j0) : ℤ) * (I.cos (d + e * x)) ^ ((-4 * j0) : ℤ) * (a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ (1 : ℤ) := by
    have sp0 : (I.sin (d + e * x)) ^ ((4 * j0) : ℤ) = ((I.sin (d + e * x)) ^ j0) ^ (4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x0]
      first | done | (congr 1; ring)
    have sp1 : (I.cos (d + e * x)) ^ ((-4 * j0) : ℤ) = ((I.cos (d + e * x)) ^ j0) ^ (-4 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    simp only [zpow_one, sp0, sp1, k1, k2, k4, k5]
    try simp only [K1, K2, K4, K5, K6]
    have hZ00 := zpow_ne_zero j0 x0
    generalize (I.sin (d + e * x)) ^ j0 = Z00 at *
    have hZ01 := zpow_ne_zero (j0*j1) x0
    generalize (I.sin (d + e * x)) ^ (j0*j1) = Z01 at *
    have hZ10 := zpow_ne_zero j0 x1
    generalize (I.cos (d + e * x)) ^ j0 = Z10 at *
    have hZ11 := zpow_ne_zero (j0*j1) x1
    generalize (I.cos (d + e * x)) ^ (j0*j1) = Z11 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]
    field_simp
    first | done | ring1 | (clear * - q0 c0 s0 p0; grind) | grind
  have N3 : c + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + a * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0)) ≠ 0 := by rw [b3]; exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)) (zpow_ne_zero _ x4)
  have y3_0 : ((I.sin (d + e * x)) ^ ((4 * j0) : ℤ)) ^ (j1 : ℤ) = ((I.sin (d + e * x)) ^ (j0*j1)) ^ (4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y3_1 : ((I.cos (d + e * x)) ^ ((-4 * j0) : ℤ)) ^ (j1 : ℤ) = ((I.cos (d + e * x)) ^ (j0*j1)) ^ (-4 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y3_4 : ((a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have K3 : (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + a * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ (j1 : ℤ) = (((I.sin (d + e * x)) ^ (j0*j1)) ^ (4 : ℤ)) * (((I.cos (d + e * x)) ^ (j0*j1)) ^ (-4 : ℤ)) * (((a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ j1) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_0, y3_1, y3_4])
  have i3 : P.powDefined (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + a * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ((↑j1)) := by
    have := L.pow.int_defined (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + a * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) (j1) (by first | exact N3 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
  have fi3 := L.alg.ne_zero _ _ i3
  have k3 : P.pow (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + a * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ((↑j1)) = (c + b * P.pow (I.tan (d + e * x)) (2 * ↑j0) + a * P.pow (I.tan (d + e * x)) (2 * (2 * ↑j0))) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have b0 : a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0)) = (a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x4; grind) | grind)
  have N0 : a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0)) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x4
  have y0_4 : ((a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have cs0 : I.sin (d + e * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have cs1 : I.cos (d + e * x) ≠ 0 := fun h => n3 (by simp only [L.fn.cot_eq, h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have g0 : I.ext.fn "g" [d, e] ≠ 0 := by assumption
  have oz : ¬1 + I.ext.fn "g" [d, e] ^ 2 * (I.tan (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ 2 = 0 := by
    rw [show 1 + I.ext.fn "g" [d, e] ^ 2 * (I.tan (d + e * x) * (I.ext.fn "g" [d, e])⁻¹) ^ 2 = (I.cos (d + e * x) ^ 2)⁻¹ by
      rw [L.fn.tan_eq]; field_simp; linear_combination q0]
    exact inv_ne_zero (pow_ne_zero 2 c0)
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [k0, k3]
     try simp only [K3]
     have hX4 := zpow_ne_zero j1 x4
     generalize (a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0))) ^ j1 = X4 at *
     try simp only [k0, k1, k2, k3, k4, k5]
     try simp only [K1, K2, K3, K4, K5, K6]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (d + e * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero (j0*j1) x0
     generalize (I.sin (d + e * x)) ^ (j0*j1) = X1 at *
     have hX2 := zpow_ne_zero j0 x1
     generalize (I.cos (d + e * x)) ^ j0 = X2 at *
     have hX3 := zpow_ne_zero (j0*j1) x1
     generalize (I.cos (d + e * x)) ^ (j0*j1) = X3 at *
     generalize P.pow (I.tan (d + e * x)) (m) = Q0 at *
     generalize hB1 : a + b * P.pow (I.fn .cot (d + e * x)) (2 * ↑j0) + c * P.pow (I.fn .cot (d + e * x)) (2 * (2 * ↑j0)) = B1 at *
     generalize hB2 : I.fn .cot (d + e * x) = B2 at *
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
       | (clear * - q0 cs0 cs1 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 p0 cs0 cs1 hB0 hB1 hB2 n1 n2 n3; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [k0, k1, k2, k3, k4, k5]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected.heads rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected.heads], fun E _ => rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected.heads rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected.heads], fun E _ => rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
