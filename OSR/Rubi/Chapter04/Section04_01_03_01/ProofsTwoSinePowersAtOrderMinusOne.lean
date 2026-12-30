module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsTwoSinePowersAtStationaryPhase
import OSR.Toolkit.RealPowers
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The release tests do not exclude the order `n = −1`. -/
def twoSineResonanceWrittenChart (r : CalculusRule) (id : String) : CalculusRule :=
  { r with id := id, conditions := r.conditions.take 5 }

def rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted : CalculusRule :=
  twoSineResonanceWrittenChart rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm
    "integration.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted"

private def twoSineResonanceSample {α : Type*} [Ring α] (v : String) : α :=
  if v = "e" then 0 else if v = "m" ∨ v = "n" then -1 else if v = "A" ∨ v = "c" then 2 else 1

/-- At `m=n=−1`, `A=c=2`, `e=0`, and the remaining parameters 1, the written divisor vanishes at a regular source point. -/
theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted_not_holds_real : ¬ rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real ?_
  intro h
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted) rfl twoSineResonanceSample (0 : ℝ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, twoSineResonanceWrittenChart, rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        PowerExtension.real, twoSineResonanceSample, intValue?_eq_some_iff, Real.rpow_neg_one, Real.rpow_natCast]
  · have H : Continuous (fun v : ℝ => Real.sin v) := Real.continuous_sin
    have h := H.continuousAt.eventually (Ioo_mem_nhds (show (-1 / 2 : ℝ) < Real.sin 0 by norm_num) (show Real.sin 0 < (1 / 2 : ℝ) by norm_num))
    filter_upwards [h] with x hx
    have h1 : 0 < 1 + Real.sin x := by linarith [hx.1]
    have h2 : 0 < 2 + Real.sin x := by linarith [hx.1]
    norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, twoSineResonanceWrittenChart, rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm, FieldInterpretation.real,
      PowerExtension.real, DefinedWithPowers, evalWithPowers, Function.update, twoSineResonanceSample,
      RealPowerIsDefined, intValue?_eq_some_iff, h1, h2]
  · norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, twoSineResonanceWrittenChart, rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm, FieldInterpretation.real,
      PowerExtension.real, DefinedWithPowers, evalWithPowers, Function.update, twoSineResonanceSample,
      RealPowerIsDefined, intValue?_eq_some_iff]

/-- The same regular source and zero written divisor also refute the complex statement. -/
theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted_not_holds_complex : ¬ rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted) rfl twoSineResonanceSample (0 : ℂ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, twoSineResonanceWrittenChart, rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
        PowerExtension.complex, twoSineResonanceSample, intValue?_eq_some_iff, Complex.cpow_neg_one, Complex.cpow_natCast]
  · have H : Continuous (fun v : ℂ => (Complex.sin v).re) := Complex.continuous_re.comp Complex.continuous_sin
    have h := H.continuousAt.eventually (Ioo_mem_nhds (show (-1 / 2 : ℝ) < (Complex.sin 0).re by norm_num) (show (Complex.sin 0).re < (1 / 2 : ℝ) by norm_num))
    filter_upwards [h] with x hx
    have h1 : 0 < 1 + (Complex.sin x).re := by linarith [hx.1]
    have h2 : 0 < 2 + (Complex.sin x).re := by linarith [hx.1]
    norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, twoSineResonanceWrittenChart, rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm, FieldInterpretation.complex,
      PowerExtension.complex, HasValueOffCuts, evalWithPowers, Function.update, twoSineResonanceSample,
      PrincipalDomain.complex, Expr.variesWith, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, intValue?_eq_some_iff, Complex.mem_slitPlane_iff, h1, h2]
  · norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAsPrinted, twoSineResonanceWrittenChart, rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm, FieldInterpretation.complex,
      PowerExtension.complex, HasValueOffCuts, evalWithPowers, Function.update, twoSineResonanceSample,
      PrincipalDomain.complex, Expr.variesWith, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, intValue?_eq_some_iff]

/-- A stationary source is constant on its domain, so multiply it by the bound variable. -/
def rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope : CalculusRule :=
  { rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm with
    id := "integration.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope"
    result := .app2 .mul (.var "x") rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm.body
    conditions := [.eq (.var "f") (.int 0)] }

/-- The stationary chart has the same source and result as the earlier two-sine rule. -/
theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope_holds_real :
    rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope_holds_real

/-- The stationary chart has the same source and result as the earlier two-sine rule. -/
theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope_holds_complex :
    rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope.HoldsForAllExponents .complex :=
  rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormAtZeroSlope_holds_complex

end OSR.Rubi
