module

public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules013To029WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
public import OSR.Toolkit.NoCommonDomain

@[expose] public section

/-! # Rubi section 7.3.4: rules whose two sides never both have a real value

`arctanh (1 / (c x))` in the integrand is real only for `c² x² > 1`, and `√(1 - c² x²)` in the result only for
`c² x² ≤ 1`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- No point has a real value of both sides, whatever the sign of `d` is. -/
theorem rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewriting_no_common_real_domain : rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewriting.NoCommonRealDomain [] := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env hc v hF hO => ?_
  obtain ⟨w, hw, hG, -⟩ := hO
  have wc : w "c" = env "c" := by rw [hw "c" (by simp [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewriting])]; simp [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewriting]
  have wx : w "x" = v := by rw [hw "x" (by simp [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewriting])]; simp [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewriting]
  simp only [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewriting, DefinedWithPowers, evalWithPowers, wc, wx, ↓definedWithPowers_pow_neg_one_iff, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real,
    ↓evalWithPowers_pow_two_real] at hF hG
  have b0 : env "c" * v ≠ 0 := by
    intro hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_eq_zero.1 hh] at hF
  have b1 : -1 < (env "c" * v)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hF
  have b2 : (env "c" * v)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hF
  have b : 1 < (env "c" * v) ^ 2 := by
    have h := sq_lt_one_iff_abs_lt_one _ |>.2 (abs_lt.2 ⟨b1, b2⟩)
    rw [inv_pow] at h
    exact (inv_lt_one₀ (by positivity)).1 h
  have k : 0 ≤ 1 + -1 * env "c" ^ 2 * v ^ 2 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hG hh
    linarith [hG.1]
  nlinarith

/-- No point has a real value of both sides, whatever the sign of `d` is. -/
theorem rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewriting_no_common_real_domain : rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewriting.NoCommonRealDomain [] := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env hc v hF hO => ?_
  obtain ⟨w, hw, hG, -⟩ := hO
  have wc : w "c" = env "c" := by rw [hw "c" (by simp [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewriting])]; simp [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewriting]
  have wx : w "x" = v := by rw [hw "x" (by simp [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewriting])]; simp [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewriting]
  simp only [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewriting, DefinedWithPowers, evalWithPowers, wc, wx, ↓definedWithPowers_pow_neg_one_iff, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real,
    ↓evalWithPowers_pow_two_real] at hF hG
  have b0 : env "c" * v ≠ 0 := by
    intro hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_eq_zero.1 hh] at hF
  have b1 : -1 < (env "c" * v)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hF
  have b2 : (env "c" * v)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hF
  have b : 1 < (env "c" * v) ^ 2 := by
    have h := sq_lt_one_iff_abs_lt_one _ |>.2 (abs_lt.2 ⟨b1, b2⟩)
    rw [inv_pow] at h
    exact (inv_lt_one₀ (by positivity)).1 h
  have k : 0 ≤ 1 + -1 * env "c" ^ 2 * v ^ 2 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hG hh
    linarith [hG.1]
  nlinarith

end OSR.Rubi
