module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.5.1.4: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution.conditions rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution.body rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution.result
      rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution.integrals rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (↑j1) := by linear_combination hj1
  have q0 := L.fn.sq (c + d * x)
  have s0 : I.sin (c + d * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (c + d * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (I.fn .cot (c + d * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.fn .cot (c + d * x)) ((2 * ↑j0 + 1)) = (I.fn .cot (c + d * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * I.fn .csc (c + d * x)) ((↑j1)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have k1 : P.pow (a + b * I.fn .csc (c + d * x)) ((↑j1)) = (a + b * I.fn .csc (c + d * x)) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have c0 : I.cos (c + d * x) ≠ 0 := fun h => n1 (by rw [L.fn.cot_eq, h, zero_mul])
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬d = 0 := by first | assumption | grind
  have p2 : ¬a = 0 := by first | assumption | grind
  have p3 : ¬b = 0 := by first | assumption | grind
  have x0 : I.sin (c + d * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (c + d * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : b ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x4 : a * I.sin (c + d * x) + b ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.fn .cot (c + d * x) = (I.sin (c + d * x)) ^ (-1 : ℤ) * (I.cos (c + d * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 p3 x0 x1 x2 x3 x4; grind) | grind)
  have N0 : I.fn .cot (c + d * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y0_0 : ((I.sin (c + d * x)) ^ (-1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = ((I.sin (c + d * x)) ^ j0) ^ (-2 : ℤ) * (I.sin (c + d * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y0_1 : ((I.cos (c + d * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = ((I.cos (c + d * x)) ^ j0) ^ (2 : ℤ) * (I.cos (c + d * x)) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.fn .cot (c + d * x)) ^ ((2 * j0 + 1) : ℤ) = (((I.sin (c + d * x)) ^ j0) ^ (-2 : ℤ) * (I.sin (c + d * x)) ^ (-1 : ℤ)) * (((I.cos (c + d * x)) ^ j0) ^ (2 : ℤ) * (I.cos (c + d * x)) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0, y0_1])
  have b1 : a + b * I.fn .csc (c + d * x) = (I.sin (c + d * x)) ^ (-1 : ℤ) * (a * I.sin (c + d * x) + b) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 p3 x0 x1 x2 x3 x4; grind) | grind)
  have N1 : a + b * I.fn .csc (c + d * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x4)
  have y1_0 : ((I.sin (c + d * x)) ^ (-1 : ℤ)) ^ (j1 : ℤ) = ((I.sin (c + d * x)) ^ j1) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y1_4 : ((a * I.sin (c + d * x) + b) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a * I.sin (c + d * x) + b) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have K1 : (a + b * I.fn .csc (c + d * x)) ^ (j1 : ℤ) = (((I.sin (c + d * x)) ^ j1) ^ (-1 : ℤ)) * (((a * I.sin (c + d * x) + b) ^ j1) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_0, y1_4])
  have b2 : a = (a) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 p3 x0 x1 x2 x3 x4; grind) | grind)
  have N2 : a ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x2
  have y2_2 : ((a) ^ (1 : ℤ)) ^ ((2 * j0 - j1) : ℤ) = ((a) ^ j0) ^ (2 : ℤ) * ((a) ^ j1) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K2 : (a) ^ ((2 * j0 - j1) : ℤ) = (((a) ^ j0) ^ (2 : ℤ) * ((a) ^ j1) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 - j1) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_2])
  have b3 : b = (b) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 p3 x0 x1 x2 x3 x4; grind) | grind)
  have N3 : b ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x3
  have y3_3 : ((b) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((b) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have b4 : a + -1 * b * I.sin (c + d * x) = (I.cos (c + d * x)) ^ (2 : ℤ) * (a) ^ (1 : ℤ) * (b) ^ (1 : ℤ) * (a * I.sin (c + d * x) + b) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 p3 x0 x1 x2 x3 x4; grind) | grind)
  have N4 : a + -1 * b * I.sin (c + d * x) ≠ 0 := by rw [b4]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x2)) (zpow_ne_zero _ x3)) (zpow_ne_zero _ x4)
  have y4_1 : ((I.cos (c + d * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.cos (c + d * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y4_2 : ((a) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a) ^ j0) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have y4_3 : ((b) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((b) ^ j0) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have y4_4 : ((a * I.sin (c + d * x) + b) ^ (-1 : ℤ)) ^ (j0 : ℤ) = ((a * I.sin (c + d * x) + b) ^ j0) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have K4 : (a + -1 * b * I.sin (c + d * x)) ^ (j0 : ℤ) = (((I.cos (c + d * x)) ^ j0) ^ (2 : ℤ)) * (((a) ^ j0) ^ (1 : ℤ)) * (((b) ^ j0) ^ (1 : ℤ)) * (((a * I.sin (c + d * x) + b) ^ j0) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b4) (by
      simp only [mul_zpow, one_zpow, y4_1, y4_2, y4_3, y4_4])
  have b5 : a + b * I.sin (c + d * x) = (a) ^ (-1 : ℤ) * (b) ^ (1 : ℤ) * (a * I.sin (c + d * x) + b) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 p3 x0 x1 x2 x3 x4; grind) | grind)
  have N5 : a + b * I.sin (c + d * x) ≠ 0 := by rw [b5]; exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ x2) (zpow_ne_zero _ x3)) (zpow_ne_zero _ x4)
  have y5_2 : ((a) ^ (-1 : ℤ)) ^ ((j0 + j1) : ℤ) = ((a) ^ j0) ^ (-1 : ℤ) * ((a) ^ j1) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have y5_3 : ((b) ^ (1 : ℤ)) ^ ((j0 + j1) : ℤ) = ((b) ^ j0) ^ (1 : ℤ) * ((b) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have y5_4 : ((a * I.sin (c + d * x) + b) ^ (1 : ℤ)) ^ ((j0 + j1) : ℤ) = ((a * I.sin (c + d * x) + b) ^ j0) ^ (1 : ℤ) * ((a * I.sin (c + d * x) + b) ^ j1) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have K5 : (a + b * I.sin (c + d * x)) ^ ((j0 + j1) : ℤ) = (((a) ^ j0) ^ (-1 : ℤ) * ((a) ^ j1) ^ (-1 : ℤ)) * (((b) ^ j0) ^ (1 : ℤ) * ((b) ^ j1) ^ (1 : ℤ)) * (((a * I.sin (c + d * x) + b) ^ j0) ^ (1 : ℤ) * ((a * I.sin (c + d * x) + b) ^ j1) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 + j1) : ℤ)) b5) (by
      simp only [mul_zpow, one_zpow, y5_2, y5_3, y5_4])
  have b6 : I.sin (c + d * x) = (I.sin (c + d * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 p3 x0 x1 x2 x3 x4; grind) | grind)
  have N6 : I.sin (c + d * x) ≠ 0 := by rw [b6]; exact zpow_ne_zero _ x0
  have y6_0 : ((I.sin (c + d * x)) ^ (1 : ℤ)) ^ ((2 * j0 + j1 + 1) : ℤ) = ((I.sin (c + d * x)) ^ j0) ^ (2 : ℤ) * ((I.sin (c + d * x)) ^ j1) ^ (1 : ℤ) * (I.sin (c + d * x)) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K6 : (I.sin (c + d * x)) ^ ((2 * j0 + j1 + 1) : ℤ) = (((I.sin (c + d * x)) ^ j0) ^ (2 : ℤ) * ((I.sin (c + d * x)) ^ j1) ^ (1 : ℤ) * (I.sin (c + d * x)) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + j1 + 1) : ℤ)) b6) (by
      simp only [mul_zpow, one_zpow, y6_0])
  have relj0a : (a ^ j0) ^ 2 = (b ^ j0) ^ 2 := by
    have h0 : a ^ 2 = b ^ 2 := by grind
    rw [← zpow_natCast (a ^ j0), ← zpow_natCast (b ^ j0), ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h0]
  have relj1a : (a ^ j1) ^ 2 = (b ^ j1) ^ 2 := by
    have h0 : a ^ 2 = b ^ 2 := by grind
    rw [← zpow_natCast (a ^ j1), ← zpow_natCast (b ^ j1), ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h0]
  have i2 : P.powDefined (a) ((2 * ↑j0 + 1) + -1 * (↑j1) + -1) := by
    have := L.pow.int_defined (a) ((2 * j0 - j1)) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 - j1) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) + -1 * (↑j1) + -1 by push_cast; ring] at this
  have fi2 := L.alg.ne_zero _ _ i2
  have k2 : P.pow (a) ((2 * ↑j0 + 1) + -1 * (↑j1) + -1) = (a) ^ ((2 * j0 - j1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) + -1 * (↑j1) + -1 : 𝕜) = (((2 * j0 - j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have i3 : P.powDefined (b) ((↑j1)) := by
    have := L.pow.int_defined (b) (j1) (by first | exact N3 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
  have fi3 := L.alg.ne_zero _ _ i3
  have k3 : P.pow (b) ((↑j1)) = (b) ^ (j1 : ℤ) := by
    rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have i4 : P.powDefined (a + -1 * b * I.sin (c + d * x)) (((2 * ↑j0 + 1) + -1) * 2⁻¹) := by
    have := L.pow.int_defined (a + -1 * b * I.sin (c + d * x)) (j0) (by first | exact N4 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ by push_cast; ring] at this
  have fi4 := L.alg.ne_zero _ _ i4
  have k4 : P.pow (a + -1 * b * I.sin (c + d * x)) (((2 * ↑j0 + 1) + -1) * 2⁻¹) = (a + -1 * b * I.sin (c + d * x)) ^ (j0 : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have i5 : P.powDefined (a + b * I.sin (c + d * x)) (((2 * ↑j0 + 1) + -1) * 2⁻¹ + (↑j1)) := by
    have := L.pow.int_defined (a + b * I.sin (c + d * x)) ((j0 + j1)) (by first | exact N5 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((j0 + j1) : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ + (↑j1) by push_cast; ring] at this
  have fi5 := L.alg.ne_zero _ _ i5
  have k5 : P.pow (a + b * I.sin (c + d * x)) (((2 * ↑j0 + 1) + -1) * 2⁻¹ + (↑j1)) = (a + b * I.sin (c + d * x)) ^ ((j0 + j1) : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ + (↑j1) : 𝕜) = (((j0 + j1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have i6 : P.powDefined (I.sin (c + d * x)) ((2 * ↑j0 + 1) + (↑j1)) := by
    have := L.pow.int_defined (I.sin (c + d * x)) ((2 * j0 + j1 + 1)) (by first | exact N6 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + j1 + 1) : ℤ)) : 𝕜) = (2 * ↑j0 + 1) + (↑j1) by push_cast; ring] at this
  have fi6 := L.alg.ne_zero _ _ i6
  have k6 : P.pow (I.sin (c + d * x)) ((2 * ↑j0 + 1) + (↑j1)) = (I.sin (c + d * x)) ^ ((2 * j0 + j1 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) + (↑j1) : 𝕜) = (((2 * j0 + j1 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cs0 : I.cos (c + d * x) ≠ 0 := fun h => n1 (by simp only [L.fn.cot_eq, h, zero_mul, mul_zero])
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1, k2, k3, k4, k5, k6]
     try simp only [K0, K1, K2, K4, K5, K6]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (c + d * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j1 x0
     generalize (I.sin (c + d * x)) ^ j1 = X1 at *
     have hX2 := zpow_ne_zero j0 x1
     generalize (I.cos (c + d * x)) ^ j0 = X2 at *
     have hX3 := zpow_ne_zero j1 x1
     generalize (I.cos (c + d * x)) ^ j1 = X3 at *
     have hX4 := zpow_ne_zero j0 x2
     generalize (a) ^ j0 = X4 at *
     have hX5 := zpow_ne_zero j1 x2
     generalize (a) ^ j1 = X5 at *
     have hX6 := zpow_ne_zero j0 x3
     generalize (b) ^ j0 = X6 at *
     have hX7 := zpow_ne_zero j1 x3
     generalize (b) ^ j1 = X7 at *
     have hX8 := zpow_ne_zero j0 x4
     generalize (a * I.sin (c + d * x) + b) ^ j0 = X8 at *
     have hX9 := zpow_ne_zero j1 x4
     generalize (a * I.sin (c + d * x) + b) ^ j1 = X9 at *
     generalize hB1 : a + b * I.fn .csc (c + d * x) = B1 at *
     generalize hB0 : I.fn .cot (c + d * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     first
       | done
       | ring1
       | (clear * - q0 rel0 relj0a relj1a cs0 hB0 hB1; grind)
       | grind
       | (clear * - q0 c0 s0 rel0 p1 p2 p3 relj0a relj1a cs0 hB0 hB1 n1 n2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2, k3, k4, k5, k6]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution .real := rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
