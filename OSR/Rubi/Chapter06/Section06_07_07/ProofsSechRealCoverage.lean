module

public import OSR.Rubi.Chapter06.Section06_07_07.ProofsSechWithConstantWeight
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsSechByRationalSubstitution
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsRule021ExpTimesSechPowerClosedForm
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.ExponentialRoot

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The stationary, rational, and hypergeometric cases cover the entire real source. -/
theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted_covered_by_variants_real :
    rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.CoveredByVariants rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.heads
      [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution, rubi06_07_07Rule021ExpTimesSechPowerClosedForm] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ (rubi06_07_07Rule021ExpTimesSechPowerClosedForm_holds_real).1
    let env : String → ℝ := fun s => if s = "F" then 1 else 0
    refine ⟨E, env, 0, hE, ?_, ?_⟩
    · intro c hc
      simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
      subst c
      norm_num [CoverageReading.real, env, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
        show ∃ k : ℤ, (0 : ℝ) = k from ⟨0, by simp⟩]
    · exact .of_forall fun t => by
        norm_num [CoverageReading.real, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, env, DefinedWithPowers, evalWithPowers,
          PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation,
          FieldInterpretation.real, Function.update, RealFunctions.sech]
  · intro E _ env t h
    have hN := h.1 _ (List.mem_singleton_self (Condition.int (.var "n")))
    simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] at hN
    have hD := h.2
    by_cases hb : env "b" = 0 ∨ env "c" = 0
    · by_cases he : env "e" = 0
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, by simp, ?_, hD⟩
        have hz : env "b" = 0 ∨ env "c" = 0 ∨ env "F" = 1 := hb.imp id Or.inl
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            stationarySech, hN, hz, he]
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, hN, hb, he]
    have hbc := not_or.mp hb
    have hpw : ∀ᶠ z in 𝓝 t, PowerExtension.real.powDefined (env "F") (env "c" * env "a" + (env "c" * env "b") * z) := by
      filter_upwards [hD] with z hz
      have hEq : env "c" * (env "a" + env "b" * z) = env "c" * env "a" + (env "c" * env "b") * z := by ring
      simpa [CoverageReading.real, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, DefinedWithPowers, evalWithPowers, Function.update,
        PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, hEq] using hz.1
    have hF := ConstantBasePowerLaws.real.near _ _ _ _ (mul_ne_zero hbc.2 hbc.1) hpw
    by_cases he : env "e" = 0
    · by_cases h1 : env "F" = 1
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            stationarySech, hN, h1, he]
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, by simp, ?_, hD⟩
        have hr := Real.log_ne_zero_of_pos_of_ne_one hF h1
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            stationarySech, sechExponentialRate, hN, he, show 0 < env "F" from hF, hbc.1, hbc.2, hr]
    · let k := env "n" * (2 : ℝ)⁻¹ + env "b" * env "c" * Real.log (env "F") * ((env "e")⁻¹ * (2 : ℝ)⁻¹)
      have hk : (env "e" * env "n" + env "b" * env "c" * Real.log (env "F")) / (2 * env "e") = k := by
        dsimp [k]; field_simp
      by_cases hi : ∃ j : ℤ, k = j
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            sechCoordinateOrder, sechExponentialRate, twiceSechSlope, hk, hN, he, hi, show 0 < env "F" from hF]
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedForm, by simp, ?_, hD⟩
        intro c hc
        simp only [rubi06_07_07Rule021ExpTimesSechPowerClosedForm, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] using hN
        · simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, he]
        · left
          simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_neg_one,
            mul_inv_rev, mul_assoc, k, he, show 0 < env "F" from hF] using hi

end OSR.Rubi
