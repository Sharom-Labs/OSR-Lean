module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedCorrected
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.1.9: corrected substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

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

theorem rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.heads rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected.heads], fun E _ => rubi04_01_09Rule026CotPowerTimesPowerOfPowerSumInCosSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
