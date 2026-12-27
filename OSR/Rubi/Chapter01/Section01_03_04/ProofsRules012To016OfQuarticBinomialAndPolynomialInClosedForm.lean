module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules012To016
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.ComplexSquareRoots
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.LiteralPowers
import OSR.FractionalPower.WithExt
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

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

attribute [local simp] intValue_neg_one intValue_two intValue_three intValue_four intValue_six

private theorem comparison_of_literal_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (env : String → 𝕜) {a b : Expr} (rel : 𝕜 → 𝕜 → Prop)
    (ha : hasOnlyIntegerLiteralExponents a = true) (hb : hasOnlyIntegerLiteralExponents b = true)
    (h : Defined I env a ∧ Defined I env b ∧ rel (eval I env a) (eval I env b)) :
    DefinedWithPowers I P env a ∧ DefinedWithPowers I P env b ∧
      rel (evalWithPowers I P env a) (evalWithPowers I P env b) := by
  have ea := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K env ha
  have eb := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K env hb
  rw [ea.2.1, eb.2.1, ea.1.1, eb.1.1]
  exact h

private def negativeLeadingSample15 {𝕜 : Type*} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "b" then -1 else if s = "c" then 2 else if s = "d" then -1 else if s = "e" then 3 else if s = "f" then -2 else if s = "g" then -1 else 1

/-- At `(a,b,c,d,e,f,g) = (1,-1,2,-1,3,-2,-1)` and `x = 0` the conditions
hold and the denominator is `-1`, but the printed arctangents require `√(-2)`. -/
theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm_not_holds_real : ¬rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined negativeLeadingSample15 (0 : ℝ)
  · intro c hc
    simp only [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ConditionHoldsWithPowers] <;>
      first
      | refine comparison_of_literal_exponents K _ Eq rfl rfl ?_
      | refine comparison_of_literal_exponents K _ Ne rfl rfl ?_
      | refine comparison_of_literal_exponents K _ (fun a b => FieldInterpretation.real.lt b a) rfl rfl ?_
    all_goals
      norm_num [negativeLeadingSample15, Defined, eval, FieldInterpretation.real]
  · have h : ContinuousAt (fun x : ℝ => -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6) 0 := by fun_prop
    have near := h (isOpen_ne.mem_nhds (show (fun x : ℝ => -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6) 0 ≠ 0 by norm_num))
    filter_upwards [near] with x hx
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.body) rfl).2.1]
    change -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, negativeLeadingSample15, Defined, eval, FieldInterpretation.real,
      zpow_natCast] at ⊢
    exact hx
  · rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.result) rfl).2.1]
    norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, negativeLeadingSample15, Defined, eval, FieldInterpretation.real]

/-- At `(a,b,c,d,e,f,g) = (1,-1,2,-1,3,-2,-1)` and `x = 0` the conditions
hold and the denominator is `-1`, but the printed arctangents require `√(-2)`. -/
theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm_not_holds_off_all_cuts : ¬rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.HoldsOffAllCuts .complex := by
  have K := PowerDerivativeLaws.complex
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined negativeLeadingSample15 (0 : ℂ)
  · intro c hc
    simp only [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ConditionHoldsWithPowers] <;>
      first
      | refine comparison_of_literal_exponents K _ Eq rfl rfl ?_
      | refine comparison_of_literal_exponents K _ Ne rfl rfl ?_
      | refine comparison_of_literal_exponents K _ (fun a b => FieldInterpretation.complex.lt b a) rfl rfl ?_
    all_goals
      norm_num [negativeLeadingSample15, Defined, eval, FieldInterpretation.complex]
  · have h : ContinuousAt (fun x : ℂ => -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6) 0 := by fun_prop
    have near := h (isOpen_ne.mem_nhds (show (fun x : ℂ => -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6) 0 ≠ 0 by norm_num))
    filter_upwards [near] with x hx
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.body) rfl).2.1]
    change -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, negativeLeadingSample15, Defined, eval, FieldInterpretation.complex,
      zpow_natCast] at ⊢
    exact hx
  · rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.result) rfl).2.1]
    norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, negativeLeadingSample15, Defined, eval, FieldInterpretation.complex, Complex.mem_slitPlane_iff]

private def negativeLeadingSample16 {𝕜 : Type*} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "c" then 3 else if s = "d" then -1 else if s = "e" then 4
  else if s = "f" then -5 else if s = "g" then -2 else 1

/-- At `(a,c,d,e,f,g) = (1,3,-1,4,-5,-2)` and `x = 0` the conditions
hold and the denominator is `-1`, but the printed arctangents require `√(-11/6)`. -/
theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm_not_holds_real : ¬rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined negativeLeadingSample16 (0 : ℝ)
  · intro c hc
    simp only [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ConditionHoldsWithPowers] <;>
      first
      | refine comparison_of_literal_exponents K _ Eq rfl rfl ?_
      | refine comparison_of_literal_exponents K _ Ne rfl rfl ?_
      | refine comparison_of_literal_exponents K _ (fun a b => FieldInterpretation.real.lt b a) rfl rfl ?_
    all_goals
      norm_num [negativeLeadingSample16, Defined, eval, FieldInterpretation.real]
  · have h : ContinuousAt (fun x : ℝ => -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6) 0 := by fun_prop
    have near := h (isOpen_ne.mem_nhds (show (fun x : ℝ => -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6) 0 ≠ 0 by norm_num))
    filter_upwards [near] with x hx
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.body) rfl).2.1]
    change -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, negativeLeadingSample16, Defined, eval, FieldInterpretation.real,
      zpow_natCast] at ⊢
    exact hx
  · rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.result) rfl).2.1]
    norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, negativeLeadingSample16, Defined, eval, FieldInterpretation.real]

/-- At `(a,c,d,e,f,g) = (1,3,-1,4,-5,-2)` and `x = 0` the conditions
hold and the denominator is `-1`, but the printed arctangents require `√(-11/6)`. -/
theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm_not_holds_off_all_cuts : ¬rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.HoldsOffAllCuts .complex := by
  have K := PowerDerivativeLaws.complex
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined negativeLeadingSample16 (0 : ℂ)
  · intro c hc
    simp only [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ConditionHoldsWithPowers] <;>
      first
      | refine comparison_of_literal_exponents K _ Eq rfl rfl ?_
      | refine comparison_of_literal_exponents K _ Ne rfl rfl ?_
      | refine comparison_of_literal_exponents K _ (fun a b => FieldInterpretation.complex.lt b a) rfl rfl ?_
    all_goals
      norm_num [negativeLeadingSample16, Defined, eval, FieldInterpretation.complex]
  · have h : ContinuousAt (fun x : ℂ => -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6) 0 := by fun_prop
    have near := h (isOpen_ne.mem_nhds (show (fun x : ℂ => -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6) 0 ≠ 0 by norm_num))
    filter_upwards [near] with x hx
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.body) rfl).2.1]
    change -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, negativeLeadingSample16, Defined, eval, FieldInterpretation.complex,
      zpow_natCast] at ⊢
    exact hx
  · rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.result) rfl).2.1]
    norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, negativeLeadingSample16, Defined, eval, FieldInterpretation.complex, Complex.mem_slitPlane_iff]

/-- At `x = -1 + 2i`, the input denominator is nonzero, but the first printed arctangent has argument `2i`. -/
theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm_not_holds_complex : ¬rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.HoldsForAllExponents .complex := by
  have K := PowerDerivativeLaws.complexWithHeads .none
  let env : String → ℂ := fun s => if s = "b" then -4 else if s = "c" then -1 else if s = "d" then 4
    else if s = "e" then 9 else if s = "f" then 2 else 1
  let t : ℂ := -1 + 2 * Complex.I
  have hK : rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, env, Complex.cpow_neg_one, Complex.cpow_ofNat,
      Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  apply not_holdsForAllExponents_of_result_not_defined rfl rfl env hK t
  · intro c hc
    simp only [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ConditionHoldsWithPowers] <;>
      first
      | refine comparison_of_literal_exponents K _ Eq rfl rfl ?_
      | refine comparison_of_literal_exponents K _ Ne rfl rfl ?_
      | refine comparison_of_literal_exponents K _ (fun a b => FieldInterpretation.complex.lt b a) rfl rfl ?_
    all_goals
      norm_num [env, Defined, eval, FieldInterpretation.complex]
  · have h : ContinuousAt (fun x : ℂ => 4 + 9 * x ^ 2 + 2 * x ^ 4 + x ^ 6) t := by fun_prop
    have near := h (isOpen_ne.mem_nhds (show (fun x : ℂ => 4 + 9 * x ^ 2 + 2 * x ^ 4 + x ^ 6) t ≠ 0 by
      intro hz; have hzre := congrArg Complex.re hz; norm_num [t, pow_succ, Complex.mul_re, Complex.mul_im] at hzre))
    filter_upwards [near] with x hx
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.body) rfl).2.1]
    change 4 + 9 * x ^ 2 + 2 * x ^ 4 + x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, env, Defined, eval, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      zpow_natCast] at ⊢
    exact hx
  · have hs : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm.result) rfl).2.1]
    norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, env, Defined, eval, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.cpow_ofNat, complex_sqrt_four, hs,
      Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
      t, pow_succ, Complex.mul_re, Complex.mul_im]


/-- At `x = -1 + 2i`, the input denominator is nonzero, but the first printed arctangent has argument `2i`. -/
theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm_not_holds_complex : ¬rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.HoldsForAllExponents .complex := by
  have K := PowerDerivativeLaws.complexWithHeads .none
  let env : String → ℂ := fun s => if s = "a" then 3 else if s = "d" then 4 else if s = "f" then -2 else 1
  let t : ℂ := -1 + 2 * Complex.I
  have hK : rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, env, Complex.cpow_neg_one, Complex.cpow_ofNat,
      Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  apply not_holdsForAllExponents_of_result_not_defined rfl rfl env hK t
  · intro c hc
    simp only [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ConditionHoldsWithPowers] <;>
      first
      | refine comparison_of_literal_exponents K _ Eq rfl rfl ?_
      | refine comparison_of_literal_exponents K _ Ne rfl rfl ?_
      | refine comparison_of_literal_exponents K _ (fun a b => FieldInterpretation.complex.lt b a) rfl rfl ?_
    all_goals
      norm_num [env, Defined, eval, FieldInterpretation.complex]
  · have h : ContinuousAt (fun x : ℂ => 4 + x ^ 2 + -(2 * x ^ 4) + x ^ 6) t := by fun_prop
    have near := h (isOpen_ne.mem_nhds (show (fun x : ℂ => 4 + x ^ 2 + -(2 * x ^ 4) + x ^ 6) t ≠ 0 by
      intro hz; have hzre := congrArg Complex.re hz; norm_num [t, pow_succ, Complex.mul_re, Complex.mul_im] at hzre))
    filter_upwards [near] with x hx
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.body) rfl).2.1]
    change 4 + x ^ 2 + -(2 * x ^ 4) + x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, env, Defined, eval, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      zpow_natCast] at ⊢
    exact hx
  · have hs : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.result) rfl).2.1]
    norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, env, Defined, eval, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.cpow_ofNat, complex_sqrt_four, hs,
      Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
      t, pow_succ, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
