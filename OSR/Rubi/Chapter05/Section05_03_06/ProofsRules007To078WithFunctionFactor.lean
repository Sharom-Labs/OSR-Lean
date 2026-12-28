module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.ProofsReciprocalPowers
public import OSR.Rubi.Chapter05.Section05_03_06.ProofsRules032To042ByRewriting
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.NoInstance
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 5.3.6: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewritingFunctionFactor.heads
    rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting_holds_real.off_all_cuts_real)

theorem rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewritingFunctionFactor.heads
    rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting_holds_off_all_cuts)

theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor.heads
    rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_off_all_cuts)

theorem rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor.heads
    rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_real.off_all_cuts_real)

theorem rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor.heads
    rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_off_all_cuts)

theorem rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewritingFunctionFactor.heads
    rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_real.off_all_cuts_real)

theorem rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewritingFunctionFactor.heads
    rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_off_all_cuts)

/-- Over ℝ no `a`, `c`, and `d` meet the conditions. -/
theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor_no_real_instance : rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real,
    ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_c := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real,
    ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_c
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_c
  have k : 0 < env "c" ^ 2 + env "a" ^ 2 * env "d" ^ 2 := by positivity
  linarith

end OSR.Rubi
