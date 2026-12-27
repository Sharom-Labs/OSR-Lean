module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
public import OSR.Toolkit.SubstitutionDomain
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule047PowerOfSinOfOneOverLinearSubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule048PowerOfCosOfOneOverLinearSubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules031To032OfLinearPowerByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules049To050WithPowersOfCosOrSinOfQuotientOfLinearByLinearBySubstitution -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.7.9: the substitution y = 1/(c + d x) over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution.conditions rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution.body rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution.result
      rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution.integrals rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (↑j0) := by linear_combination hj0
  have q0 := L.fn.sq (e * (a + b * x) * (c + d * x)⁻¹)
  have q1 := L.fn.sq (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)
  have h1 : P.powDefined (I.sin (e * (a + b * x) * (c + d * x)⁻¹)) ((↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.sin (e * (a + b * x) * (c + d * x)⁻¹)) ((↑j0)) = (I.sin (e * (a + b * x) * (c + d * x)⁻¹)) ^ (j0 : ℤ) := by
    rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have p0 : ¬b * c + -1 * a * d = 0 := by first | assumption | grind
  have p1 : ¬e = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬d = 0 := by first | assumption | grind
  have x0 : I.sin (e * (a + b * x) * (c + d * x)⁻¹) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.sin (e * (a + b * x) * (c + d * x)⁻¹) = (I.sin (e * (a + b * x) * (c + d * x)⁻¹)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 q1 p0 p1 p2 p3 x0 x2; grind) | grind)
  have N0 : I.sin (e * (a + b * x) * (c + d * x)⁻¹) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x0
  have y0_0 : ((I.sin (e * (a + b * x) * (c + d * x)⁻¹)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((I.sin (e * (a + b * x) * (c + d * x)⁻¹)) ^ j0) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have b1 : I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹) = (I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 q1 p0 p1 p2 p3 x0 x2; grind) | grind)
  have N1 : I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x2
  have y1_2 : ((I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ^ j0) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have i1 : P.powDefined (I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ((↑j0)) := by
    have := L.pow.int_defined (I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = (↑j0) by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ((↑j0)) = (I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ^ (j0 : ℤ) := by
    rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1]
     try simp only []
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (e * (a + b * x) * (c + d * x)⁻¹)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x2
     generalize (I.sin (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ^ j0 = X1 at *
     generalize hB0 : I.sin (e * (a + b * x) * (c + d * x)⁻¹) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     try field_simp at hB0
     first
       | done
       | ring1
       | (clear * - q0 q1 hB0; grind)
       | grind
       | (clear * - q0 q1 p0 p1 p2 p3 hB0 n1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

theorem rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution.conditions rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution.body rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution.result
      rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution.integrals rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (↑j0) := by linear_combination hj0
  have q0 := L.fn.sq (e * (a + b * x) * (c + d * x)⁻¹)
  have q1 := L.fn.sq (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)
  have h1 : P.powDefined (I.cos (e * (a + b * x) * (c + d * x)⁻¹)) ((↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.cos (e * (a + b * x) * (c + d * x)⁻¹)) ((↑j0)) = (I.cos (e * (a + b * x) * (c + d * x)⁻¹)) ^ (j0 : ℤ) := by
    rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have p0 : ¬b * c + -1 * a * d = 0 := by first | assumption | grind
  have p1 : ¬e = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬d = 0 := by first | assumption | grind
  have x1 : I.cos (e * (a + b * x) * (c + d * x)⁻¹) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.cos (e * (a + b * x) * (c + d * x)⁻¹) = (I.cos (e * (a + b * x) * (c + d * x)⁻¹)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 q1 p0 p1 p2 p3 x1 x3; grind) | grind)
  have N0 : I.cos (e * (a + b * x) * (c + d * x)⁻¹) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
  have y0_1 : ((I.cos (e * (a + b * x) * (c + d * x)⁻¹)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((I.cos (e * (a + b * x) * (c + d * x)⁻¹)) ^ j0) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have b1 : I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹) = (I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 q1 p0 p1 p2 p3 x1 x3; grind) | grind)
  have N1 : I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x3
  have y1_3 : ((I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ^ j0) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have i1 : P.powDefined (I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ((↑j0)) := by
    have := L.pow.int_defined (I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = (↑j0) by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ((↑j0)) = (I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ^ (j0 : ℤ) := by
    rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1]
     try simp only []
     have hX0 := zpow_ne_zero j0 x1
     generalize (I.cos (e * (a + b * x) * (c + d * x)⁻¹)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x3
     generalize (I.cos (b * e * d⁻¹ + -1 * e * (b * c + -1 * a * d) * (1 * (c + d * x)⁻¹) * d⁻¹)) ^ j0 = X1 at *
     generalize hB0 : I.cos (e * (a + b * x) * (c + d * x)⁻¹) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     try field_simp at hB0
     first
       | done
       | ring1
       | (clear * - q0 q1 hB0; grind)
       | grind
       | (clear * - q0 q1 p0 p1 p2 p3 hB0 n1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
