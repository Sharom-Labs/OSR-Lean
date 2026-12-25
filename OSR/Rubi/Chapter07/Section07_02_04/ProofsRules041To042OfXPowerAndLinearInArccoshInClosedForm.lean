module

public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules041To042
public import OSR.Toolkit.NoCommonDomain
import OSR.Rubi.Chapter07.Section07_02_04.ProofsRules041To042OfXPowerAndLinearInArccoshInClosedFormPart2 -- shake: keep (proof discovery)

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: the rules with `₃F₂` have no real point

`arccosh (c x)` is real for `c x ≥ 1`, and `√(1 - c² x²)` in the results for `|c x| ≤ 1`. That leaves
`c x = 1`, where the integrand divides by zero.

For `c x > 1` there is an antiderivative in powers of `1/(c² x²)`, with `₂F₁(1/2, -m/2; 1 - m/2; 1/(c² x²))` and
`₃F₂(1, -m/2, (1 - m)/2; 1 - m/2, 1 - m/2; 1/(c² x²))`. This `₃F₂` is outside the domain on which `HypergeometricPFQ` is
defined here. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- No point has a real value of both sides. -/
theorem rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedForm_no_common_real_domain : rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedForm.NoCommonRealDomain rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedForm.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env hc v hF hO => ?_
  obtain ⟨w, hw, hG, -⟩ := hO
  have wc : w "c" = env "c" := by rw [hw "c" (by simp [rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedForm])]; simp [rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedForm]
  have wx : w "x" = v := by rw [hw "x" (by simp [rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedForm])]; simp [rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedForm]
  have hE := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedForm, DefinedWithPowers, evalWithPowers, wc, wx, ↓definedWithPowers_pow_neg_one_iff] at hF hG
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hE
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff] at hF hG hE
  have h1 := hF.1.2
  have h2 := hG.1.1.1.2.1
  have h3 : env "c" * v = 1 := by nlinarith
  have h4 : env "d" + env "e" * v ^ 2 = 0 := by
    linear_combination v ^ 2 * hE - env "d" * (env "c" * v + 1) * h3
  exact hF.2.2 (by rw [h4, Real.sqrt_zero])

/-- No point has a real value of both sides. -/
theorem rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedForm_no_common_real_domain : rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedForm.NoCommonRealDomain rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedForm.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env hc v hF hO => ?_
  obtain ⟨w, hw, hG, -⟩ := hO
  have wc : w "c" = env "c" := by rw [hw "c" (by simp [rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedForm])]; simp [rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedForm]
  have wx : w "x" = v := by rw [hw "x" (by simp [rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedForm])]; simp [rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedForm]
  have hE := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedForm, DefinedWithPowers, evalWithPowers, wc, wx, ↓definedWithPowers_pow_neg_one_iff] at hF hG
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hE
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff] at hF hG hE
  have h1 := hF.1.2
  have h2 := hG.1.1.1.2.1
  have h3 : env "c" * v = 1 := by nlinarith
  have h4 : env "d2" + env "e2" * v = 0 := by
    linear_combination v * hE - env "d2" * h3
  exact absurd hF.2 (by simp [h4])

end OSR.Rubi
