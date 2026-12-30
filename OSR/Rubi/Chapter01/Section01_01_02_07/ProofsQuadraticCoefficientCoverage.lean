module

public import OSR.Toolkit.VariantCoverage
public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsAtDegenerateQuadraticCoefficients
public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules003To063ByRewriting

@[expose] public section

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower Filter Topology

local notation "source" => rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm
local notation "zeroIntercept" => rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept
local notation "constantBase" => rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase
local notation "nonzero" => rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate

private theorem sameSource : ∀ v ∈ [zeroIntercept, constantBase, nonzero],
    v.x = (source).x ∧ v.body = (source).body ∧ v.independent = (source).independent := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨rfl, rfl, rfl⟩
  obtain rfl := List.mem_singleton.mp hv
  exact ⟨rfl, rfl, rfl⟩

/-- Separate the zero intercept, constant base, and two-nonzero-coefficient cases. -/
theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm_covered_by_variants_real :
    CalculusRule.CoveredByVariants source [] [zeroIntercept, constantBase, nonzero] .real := by
  refine ⟨by simp, sameSource, ?_, ?_⟩
  · refine ⟨HeadInterpretation.none, fun s => if s = "a" then 1 else 0, 1,
      by simp [HeadInterpretation.Admits], by simp [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm],
      Eventually.of_forall fun x => ?_⟩
    norm_num [CoverageReading.real, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, Function.update_of_ne, intValue?_eq_some_iff, Real.rpow_neg_one]
  · intro E _ env t ht
    by_cases ha : env "a" = 0
    · refine ⟨zeroIntercept, by simp, ?_, ht.2⟩
      simpa [CoverageReading.real, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha
    by_cases hb : env "b" = 0
    · refine ⟨constantBase, by simp, ?_, ht.2⟩
      simpa [CoverageReading.real, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hb
    · refine ⟨nonzero, by simp, ?_, ht.2⟩
      simpa [CoverageReading.real, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using And.intro ha hb

/-- Separate the zero intercept, constant base, and two-nonzero-coefficient cases. -/
theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm_covered_by_variants_complex :
    CalculusRule.CoveredByVariants source [] [zeroIntercept, constantBase, nonzero] .complex := by
  refine ⟨by simp, sameSource, ?_, ?_⟩
  · refine ⟨HeadInterpretation.none, fun s => if s = "a" then 1 else 0, 1,
      by simp [HeadInterpretation.Admits], by simp [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm],
      Eventually.of_forall fun x => ?_⟩
    norm_num [CoverageReading.complex, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Function.update_of_ne,
      Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, Complex.slitPlane, intValue?_eq_some_iff, Complex.cpow_neg_one]
  · intro E _ env t ht
    by_cases ha : env "a" = 0
    · refine ⟨zeroIntercept, by simp, ?_, ht.2⟩
      simpa [CoverageReading.complex, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using ha
    by_cases hb : env "b" = 0
    · refine ⟨constantBase, by simp, ?_, ht.2⟩
      simpa [CoverageReading.complex, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hb
    · refine ⟨nonzero, by simp, ?_, ht.2⟩
      simpa [CoverageReading.complex, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using And.intro ha hb

end OSR.Rubi
