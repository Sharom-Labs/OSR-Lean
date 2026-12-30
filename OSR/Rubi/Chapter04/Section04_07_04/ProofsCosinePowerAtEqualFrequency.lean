module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules034To053OfThreePowersOfSinOrCos
public import OSR.Rubi.Chapter04.Section04_07_04.ProofsCosinePowerAtResonance
import Mathlib.Tactic.TypeStar
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! The frequency test does not exclude the constant divisor `m + 1 = 0`. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def cosinePowerPoleSample {K : Type*} [Ring K] (v : String) : K :=
  if v = "a" ∨ v = "c" then 0 else if v = "m" then -1 else 1

/-- With `m = -1`, `a = c = 0` and `b = d = e = 1`, the input is defined near zero but the displayed divisor vanishes identically. -/
private theorem cosine_power_pole_not_holds_complex : ¬ rubi04_07_04Rule053CosPowerTimesSinClosedForm.HoldsForAllExponents .complex := by
  intro h
  have hD := h
  change rubi04_07_04Rule053CosPowerTimesSinClosedForm.HoldsOnDomain _ _ _ _ rubi04_07_04Rule053CosPowerTimesSinClosedForm.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_07_04Rule053CosPowerTimesSinClosedForm) rfl cosinePowerPoleSample (0 : ℂ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi04_07_04Rule053CosPowerTimesSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rubi04_07_04Rule053CosPowerTimesSinClosedForm, cosinePowerPoleSample, FieldInterpretation.complex, PowerExtension.complex, HasValueOffCuts, evalWithPowers, Function.update, intValue?_eq_some_iff, intValue_real_neg_one, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]
  · have hn : ∀ᶠ v : ℂ in 𝓝 0, Complex.cos v ∈ Complex.slitPlane :=
      (show ContinuousAt (Complex.cos) 0 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [hn] with v hv
    norm_num [rubi04_07_04Rule053CosPowerTimesSinClosedForm, cosinePowerPoleSample, FieldInterpretation.complex, PowerExtension.complex, HasValueOffCuts, evalWithPowers, Function.update, intValue?_eq_some_iff, intValue_real_neg_one, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]
    exact Or.inl hv
  · norm_num [rubi04_07_04Rule053CosPowerTimesSinClosedForm, cosinePowerPoleSample, FieldInterpretation.complex, PowerExtension.complex, HasValueOffCuts, evalWithPowers, Function.update, intValue?_eq_some_iff, intValue_real_neg_one, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]

/-- With `m = -1` the release tests hold, but the displayed divisor vanishes. -/
theorem rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted_not_holds_complex : ¬ rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted.HoldsForAllExponents .complex := by
  intro h
  apply cosine_power_pole_not_holds_complex
  intro env hc t hF
  exact h env (fun c hm => hc c (List.mem_of_mem_take hm)) t hF

end OSR.Rubi
