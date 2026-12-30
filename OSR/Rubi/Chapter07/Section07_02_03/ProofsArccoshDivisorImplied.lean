module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_03.StatedRules001To025
import OSR.Rubi.Chapter07.Section07_02_03.ProofsRules001To025OfPowerOfLinearInArccosh
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! For these two declarations the printed nonzero factors already imply the added test. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The tests `b ≠ 0`, `c ≠ 0`, and `n ≠ -1` already ensure that the displayed divisor is nonzero. -/
theorem rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm_holds_complex :
    rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  have H := rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex
  intro env hc t hF
  apply H env _ t hF
  simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm, rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList,
    evalWithPowers] at hc ⊢
  exact ⟨hc.1, hc.2.1, ⟨⟨hc.2.2.1, hc.2.2.2.1⟩, fun h => hc.2.1 (by linear_combination h)⟩⟩

/-- The tests `b ≠ 0`, `c ≠ 0`, and `n ≠ -1` already ensure that the displayed divisor is nonzero. -/
theorem rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm_holds_complex :
    rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm.HoldsForAllExponents .complex := by
  have H := rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate_holds_complex
  intro env hc t hF
  apply H env _ t hF
  simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList,
    evalWithPowers] at hc ⊢
  exact ⟨hc.1, hc.2.1, hc.2.2.1, ⟨⟨hc.2.2.2.1, hc.2.2.2.2.1⟩, fun h => hc.2.2.1 (by linear_combination h)⟩⟩

private def zeroArccoshCoefficient (v : String) : ℂ :=
  if v = "b" then 0 else if v = "d" ∨ v = "d2" then -1 else 1

private theorem arccosh_sample_near_two : ∀ᶠ v : ℂ in 𝓝 2,
    1 + v ∈ Complex.slitPlane ∧ -1 + v ∈ Complex.slitPlane ∧
    -1 + v ^ 2 ∈ Complex.slitPlane := by
  have h (f : ℂ → ℂ) (hc : ContinuousAt f 2) (hf : f 2 ∈ Complex.slitPlane) :
      ∀ᶠ v in 𝓝 (2 : ℂ), f v ∈ Complex.slitPlane :=
    hc.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hf)
  exact (h (fun v => 1 + v) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])).and
    ((h (fun v => -1 + v) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])).and
      (h (fun v => -1 + v ^ 2) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])))

local macro "sample_value" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, zeroArccoshCoefficient, HasValueOffCuts, ConditionHoldsWithPrincipalValues,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update, PrincipalDomain.complex,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
    intValue?_eq_some_iff, Complex.cpow_natCast, Complex.cpow_neg_one])

/-- Keep the printed proportionality and exponent tests, without adding nonzero coefficients. -/
def rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm with
    id := rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm.id ++ "AsPrinted"
    conditions := rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm.conditions.take 2 }

/-- At `x = 2`, set `b = 0`, `a = c = n = 1`, and take the denominator radicands
    `x² - 1`. The source has a value, while the written answer divides by zero. -/
theorem rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormAsPrinted_not_holds_complex : ¬ rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponents .complex := by
  intro h
  change rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormAsPrinted.body at h
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormAsPrinted) rfl zeroArccoshCoefficient (2 : ℂ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormAsPrinted, rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> sample_value [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormAsPrinted, rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm]
  · filter_upwards [arccosh_sample_near_two] with v ⟨hp, hm, hq⟩
    sample_value [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormAsPrinted, rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm, hp, hm, hq,
      Complex.slitPlane_ne_zero hp, Complex.slitPlane_ne_zero hm, Complex.slitPlane_ne_zero hq, complex_sqrt_eq_zero]
    exact (by simpa [sub_eq_add_neg, add_comm] using hm : v - 1 ∈ Complex.slitPlane)
  · sample_value [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormAsPrinted, rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm]

/-- Keep the printed proportionality and exponent tests, without adding nonzero coefficients. -/
def rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted : CalculusRule :=
  { rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm with
    id := rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm.id ++ "AsPrinted"
    conditions := rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm.conditions.take 3 }

/-- At `x = 2`, set `b = 0`, `a = c = n = 1`, and take the denominator radicands
    `1+x` and `x-1`. The source has a value, while the written answer divides by zero. -/
theorem rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted_not_holds_complex : ¬ rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponents .complex := by
  intro h
  change rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted.body at h
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted) rfl zeroArccoshCoefficient (2 : ℂ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> sample_value [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm]
  · filter_upwards [arccosh_sample_near_two] with v ⟨hp, hm, hq⟩
    sample_value [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm, hp, hm, hq,
      Complex.slitPlane_ne_zero hp, Complex.slitPlane_ne_zero hm, Complex.slitPlane_ne_zero hq, complex_sqrt_eq_zero]
    exact (by simpa [sub_eq_add_neg, add_comm] using hm : v - 1 ∈ Complex.slitPlane)
  · sample_value [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm]

end OSR.Rubi
