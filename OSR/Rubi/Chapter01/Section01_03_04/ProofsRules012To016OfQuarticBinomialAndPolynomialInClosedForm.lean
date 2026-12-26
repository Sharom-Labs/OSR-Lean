module

public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules012To016
import OSR.Calculus
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.Section01_03_04

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

end OSR.Rubi.Section01_03_04

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit Filter Topology

attribute [local simp] intValue_neg_one intValue_two intValue_three intValue_four intValue_six

private def negativeLeadingSample15 {𝕜 : Type*} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "b" then -1 else if s = "c" then 2 else if s = "d" then -1 else if s = "e" then 3 else if s = "f" then -2 else if s = "g" then -1 else 1

/-- A printed arctangent argument takes a square root of a negative number, although
all the parameter conditions hold and the denominator is nonzero at `x = 0`. -/
theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm_not_holds_real : ¬rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.Holds .real := by
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined negativeLeadingSample15 (0 : ℝ)
  · norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, negativeLeadingSample15, Condition.Holds, Defined, eval,
      FieldInterpretation.real]
  · have h : ContinuousAt (fun x : ℝ => -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6) 0 := by fun_prop
    have near := h (isOpen_ne.mem_nhds (show (fun x : ℝ => -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6) 0 ≠ 0 by norm_num))
    filter_upwards [near] with x hx
    change -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, negativeLeadingSample15, Defined, eval, FieldInterpretation.real,
      zpow_natCast] at ⊢
    exact hx
  · norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, negativeLeadingSample15, Defined, eval, FieldInterpretation.real]

/-- A printed arctangent argument takes a square root of a negative number, although
all the parameter conditions hold and the denominator is nonzero at `x = 0`. -/
theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm_not_holds_complex : ¬rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.Holds .complex := by
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined negativeLeadingSample15 (0 : ℂ)
  · norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, negativeLeadingSample15, Condition.Holds, Defined, eval,
      FieldInterpretation.complex]
  · have h : ContinuousAt (fun x : ℂ => -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6) 0 := by fun_prop
    have near := h (isOpen_ne.mem_nhds (show (fun x : ℂ => -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6) 0 ≠ 0 by norm_num))
    filter_upwards [near] with x hx
    change -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, negativeLeadingSample15, Defined, eval, FieldInterpretation.complex,
      zpow_natCast] at ⊢
    exact hx
  · norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, negativeLeadingSample15, Defined, eval, FieldInterpretation.complex, Complex.mem_slitPlane_iff]

private def negativeLeadingSample16 {𝕜 : Type*} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "c" then 3 else if s = "d" then -1 else if s = "e" then 4
  else if s = "f" then -5 else if s = "g" then -2 else 1

/-- A printed arctangent argument takes a square root of a negative number, although
all the parameter conditions hold and the denominator is nonzero at `x = 0`. -/
theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm_not_holds_real : ¬rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.Holds .real := by
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined negativeLeadingSample16 (0 : ℝ)
  · norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, negativeLeadingSample16, Condition.Holds, Defined, eval,
      FieldInterpretation.real]
  · have h : ContinuousAt (fun x : ℝ => -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6) 0 := by fun_prop
    have near := h (isOpen_ne.mem_nhds (show (fun x : ℝ => -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6) 0 ≠ 0 by norm_num))
    filter_upwards [near] with x hx
    change -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, negativeLeadingSample16, Defined, eval, FieldInterpretation.real,
      zpow_natCast] at ⊢
    exact hx
  · norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, negativeLeadingSample16, Defined, eval, FieldInterpretation.real]

/-- A printed arctangent argument takes a square root of a negative number, although
all the parameter conditions hold and the denominator is nonzero at `x = 0`. -/
theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm_not_holds_complex : ¬rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.Holds .complex := by
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined negativeLeadingSample16 (0 : ℂ)
  · norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, negativeLeadingSample16, Condition.Holds, Defined, eval,
      FieldInterpretation.complex]
  · have h : ContinuousAt (fun x : ℂ => -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6) 0 := by fun_prop
    have near := h (isOpen_ne.mem_nhds (show (fun x : ℂ => -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6) 0 ≠ 0 by norm_num))
    filter_upwards [near] with x hx
    change -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, negativeLeadingSample16, Defined, eval, FieldInterpretation.complex,
      zpow_natCast] at ⊢
    exact hx
  · norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, negativeLeadingSample16, Defined, eval, FieldInterpretation.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
