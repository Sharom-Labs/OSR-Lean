module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowers
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The release tests of this rule do not exclude a stationary phase. -/
def stationaryTwoSineWrittenChart (r : CalculusRule) (id : String) : CalculusRule :=
  { r with id := id, conditions := r.conditions.take 4 }

def rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted : CalculusRule :=
  stationaryTwoSineWrittenChart rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm
    "integration.rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted"

private def stationarySineSample {α : Type*} [Ring α] (v : String) : α :=
  if v = "f" ∨ v = "e" ∨ v = "A" then 0 else if v = "d" then -1 else 1

/-- At `f=e=A=0`, `d=-1`, and all other coefficients and powers equal to `1`, the source has a value everywhere. The displayed divisor is zero. -/
theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted_not_holds_real : ¬ rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real ?_
  intro h
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted) rfl stationarySineSample (0 : ℝ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, stationaryTwoSineWrittenChart, rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        PowerExtension.real, stationarySineSample, intValue?_eq_some_iff, Real.rpow_neg_one, Real.rpow_natCast]
  · filter_upwards with x
    norm_num [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, stationaryTwoSineWrittenChart, rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm, FieldInterpretation.real,
      PowerExtension.real, DefinedWithPowers, evalWithPowers, Function.update, stationarySineSample,
      RealPowerIsDefined, intValue?_eq_some_iff]
  · norm_num [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, stationaryTwoSineWrittenChart, rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm, FieldInterpretation.real,
      PowerExtension.real, DefinedWithPowers, evalWithPowers, Function.update, stationarySineSample,
      RealPowerIsDefined, intValue?_eq_some_iff]

/-- The same regular source and zero written divisor also refute the complex statement. -/
theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted_not_holds_complex : ¬ rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted) rfl stationarySineSample (0 : ℂ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, stationaryTwoSineWrittenChart, rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
        PowerExtension.complex, stationarySineSample, intValue?_eq_some_iff, Complex.cpow_neg_one, Complex.cpow_natCast]
  · filter_upwards with x
    norm_num [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, stationaryTwoSineWrittenChart, rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm, FieldInterpretation.complex,
      PowerExtension.complex, HasValueOffCuts, evalWithPowers, Function.update, stationarySineSample,
      PrincipalDomain.complex, Expr.variesWith, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]
  · norm_num [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, stationaryTwoSineWrittenChart, rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm, FieldInterpretation.complex,
      PowerExtension.complex, HasValueOffCuts, evalWithPowers, Function.update, stationarySineSample,
      PrincipalDomain.complex, Expr.variesWith, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, intValue?_eq_some_iff]

/-- A stationary source is constant on its domain, so multiply it by the bound variable. -/
def rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope : CalculusRule :=
  { rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm with
    id := "integration.rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope"
    result := .app2 .mul (.var "x") rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm.body
    conditions := [.eq (.var "f") (.int 0)] }

theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope_holds_real : rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope.HoldsForAllExponents .real := by
  intro env hc x hF
  have hf : env "f" = 0 := by simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex] using (hc _ List.mem_cons_self).2.2
  let F := evalWithPowers FieldInterpretation.real PowerExtension.real env rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm.body
  have hEval (v : ℝ) : evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm.body = F := by
    simp [F, rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm, evalWithPowers, Function.update, hf, FieldInterpretation.real]
  refine ⟨hF.mono (fun v hv => ?_), ?_⟩
  · exact ⟨trivial, hv⟩
  · change HasDerivAt (fun v => v * evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm.body)
      (evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" x) rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm.body) x
    rw [hEval x]
    have hC : HasDerivAt (fun v => v * F) F x := by
      simpa using (hasDerivAt_id' x).mul_const F
    refine hC.congr_of_eventuallyEq ?_
    exact Eventually.of_forall (fun v => by dsimp only; rw [hEval])

theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope_holds_complex : rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope.HoldsForAllExponents .complex := by
  intro env hc x hF
  have hf : env "f" = 0 := by simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex] using (hc _ List.mem_cons_self).2.2
  let F := evalWithPowers FieldInterpretation.complex PowerExtension.complex env rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm.body
  have hEval (v : ℂ) : evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v) rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm.body = F := by
    simp [F, rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm, evalWithPowers, Function.update, hf, FieldInterpretation.complex]
  refine ⟨hF.mono (fun v hv => ?_), ?_⟩
  · exact ⟨trivial, hv⟩
  · change HasDerivAt (fun v => v * evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v) rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm.body)
      (evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" x) rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm.body) x
    rw [hEval x]
    have hC : HasDerivAt (fun v => v * F) F x := by
      simpa using (hasDerivAt_id' x).mul_const F
    refine hC.congr_of_eventuallyEq ?_
    exact Eventually.of_forall (fun v => by dsimp only; rw [hEval])

end OSR.Rubi
