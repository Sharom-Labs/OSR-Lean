module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules005To076
import OSR.Toolkit.HeadFree
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RealRule
import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Real reciprocal substitutions with signed monomial weights -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The reciprocal preserves each phase power. The weight can be split when the scale
is positive or the weight exponent is integral. -/
def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight : CalculusRule := { rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate with
  id := "integration.rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:57"
  conditions := [.or (.int (.var "m")) (.gt (.var "e") (.int 0))] }

noncomputable def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight.heads := rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate.heads

theorem rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight.heads rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight.heads, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate.heads, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads], fun E _ => substitutionHoldsForAllExponents_withHeadInterpretation E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env H₀ => by
      have hel : (∃ j : ℤ, env "m" = j) ∨ 0 < env "e" := by
        rcases (H₀ _ (List.mem_of_getElem? (i := 0) rfl)) with hi | hp
        · exact .inl (exists_int_eq_of_condition hi)
        · exact .inr (by simpa [evalWithPowers, FieldInterpretation.real] using hp.2.2)
      refine ⟨-(env "e") ^ env "m", fun v => v⁻¹, fun v hF => ?_⟩
      dsimp only [rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
        RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
        RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
        RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have L := InterpretationLaws.real
      have O := InterpretationLawsNearPoint.real
      have J := PowerIdentities.real
      have hm : PowerExtension.real.powDefined (env "e" * v) (env "m") := hF.1
      have hn : PowerExtension.real.powDefined v (env "n") := hF.2.1
      obtain ⟨de, dv, ev⟩ := O.scale _ _ _ hel hm
      have hv := L.pow.ne_zero _ _ dv
      obtain ⟨dn', en'⟩ := J.pow_reciprocal_neg hn (neg_one_mul (env "n"))
      obtain ⟨dm', em'⟩ := L.pow_reciprocal J dv
      obtain ⟨d2', e2'⟩ := L.pow_add_two dm'
      have k₂ := L.alg.ne_zero _ _ dv
      change v⁻¹ ^ (-1 * env "n") = v ^ env "n" at en'
      change (env "e" * v) ^ env "m" = (env "e") ^ env "m" * v ^ env "m" at ev
      change v⁻¹ ^ env "m" = (v ^ env "m")⁻¹ at em'
      change v⁻¹ ^ (env "m" + 2) = v⁻¹ ^ env "m" * v⁻¹ ^ 2 at e2'
      change v ^ env "m" ≠ 0 at k₂
      rw [en', e2', em', inv_pow]
      refine ⟨hv, fun E hE hx => ?_, by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;>
            first | assumption | positivity, _, RealRule.hasStrictDerivAt_inv hv,
        neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
      · rw [hx, hE "e" (by decide) (by decide), hE "m" (by decide) (by decide)]
        refine ⟨by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;> assumption, ?_⟩
        rw [ev, em', mul_assoc, mul_assoc, mul_inv_cancel₀ k₂, mul_one, neg_one_mul]
      · rw [ev]
        generalize v ^ env "m" = V at *
        field_simp)⟩

theorem rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight_instance_real :
    let r := rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 1 else if s = "e" then -1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" (-1)) r.body := by
  norm_num [rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRealReciprocalWeight, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff]
  exact ⟨0, by norm_num⟩

/-- The reciprocal preserves each phase power. The weight can be split when the scale
is positive or the weight exponent is integral. -/
def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight : CalculusRule := { rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate with
  id := "integration.rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:58"
  conditions := [.or (.int (.var "m")) (.gt (.var "e") (.int 0))] }

noncomputable def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight.heads := rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate.heads

theorem rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight.heads rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight.heads, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate.heads, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads], fun E _ => substitutionHoldsForAllExponents_withHeadInterpretation E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env H₀ => by
      have hel : (∃ j : ℤ, env "m" = j) ∨ 0 < env "e" := by
        rcases (H₀ _ (List.mem_of_getElem? (i := 0) rfl)) with hi | hp
        · exact .inl (exists_int_eq_of_condition hi)
        · exact .inr (by simpa [evalWithPowers, FieldInterpretation.real] using hp.2.2)
      refine ⟨-(env "e") ^ env "m", fun v => v⁻¹, fun v hF => ?_⟩
      dsimp only [rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
        RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
        RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
        RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have L := InterpretationLaws.real
      have O := InterpretationLawsNearPoint.real
      have J := PowerIdentities.real
      have hm : PowerExtension.real.powDefined (env "e" * v) (env "m") := hF.1
      have hn : PowerExtension.real.powDefined v (env "n") := hF.2.1
      obtain ⟨de, dv, ev⟩ := O.scale _ _ _ hel hm
      have hv := L.pow.ne_zero _ _ dv
      obtain ⟨dn', en'⟩ := J.pow_reciprocal_neg hn (neg_one_mul (env "n"))
      obtain ⟨dm', em'⟩ := L.pow_reciprocal J dv
      obtain ⟨d2', e2'⟩ := L.pow_add_two dm'
      have k₂ := L.alg.ne_zero _ _ dv
      change v⁻¹ ^ (-1 * env "n") = v ^ env "n" at en'
      change (env "e" * v) ^ env "m" = (env "e") ^ env "m" * v ^ env "m" at ev
      change v⁻¹ ^ env "m" = (v ^ env "m")⁻¹ at em'
      change v⁻¹ ^ (env "m" + 2) = v⁻¹ ^ env "m" * v⁻¹ ^ 2 at e2'
      change v ^ env "m" ≠ 0 at k₂
      rw [en', e2', em', inv_pow]
      refine ⟨hv, fun E hE hx => ?_, by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;>
            first | assumption | positivity, _, RealRule.hasStrictDerivAt_inv hv,
        neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
      · rw [hx, hE "e" (by decide) (by decide), hE "m" (by decide) (by decide)]
        refine ⟨by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;> assumption, ?_⟩
        rw [ev, em', mul_assoc, mul_assoc, mul_inv_cancel₀ k₂, mul_one, neg_one_mul]
      · rw [ev]
        generalize v ^ env "m" = V at *
        field_simp)⟩

theorem rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight_instance_real :
    let r := rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 1 else if s = "e" then -1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" (-1)) r.body := by
  norm_num [rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRealReciprocalWeight, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
