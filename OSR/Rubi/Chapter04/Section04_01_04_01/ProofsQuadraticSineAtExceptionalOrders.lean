module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_01.StatedRules001To019
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowers
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Restore the printed coefficient equality without a denominator guard. -/
def rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm with
    id := "integration.rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted"
    conditions := rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm.conditions.take 1 }

private def sineQuadraticResonanceSample {K : Type*} [Field K] (π : K) (v : String) : K :=
  if v = "e" then π / 2 else if v = "m" then -1 else if v = "A" then 0 else 1

/-- The stationary integrand can be integrated without using the printed divisor. -/
def rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtZeroSlope : CalculusRule :=
  { rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm with
    id := "integration.rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtZeroSlope"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm.body }

/-- At order −1 the printed equality forces `A = 0`; the source reduces to `C sin(e + f*x)/b`. -/
def rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne : CalculusRule :=
  { rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm with
    id := "integration.rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne"
    conditions := rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm.conditions.take 1 ++
      [.eq (.var "m") (.int (-1)), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0)]
    result := .app2 .mul (.app2 .mul (.int (-1)) (.var "C"))
      (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) }

private theorem sine_quadratic_resonance_value {K : Type*} [Field K] {b f C u : K}
    (hb : b ≠ 0) (hf : f ≠ 0) (hu : u ≠ 0) :
    C * (u * f * (f⁻¹ * b⁻¹)) = u⁻¹ * b⁻¹ * (C * u ^ 2) := by
  field_simp

/-- At `m = −1`, `A = 0`, `e = π/2`, and `b = f = C = 1`, the displayed divisor is zero on a regular source neighborhood. -/
theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted_not_holds_real : ¬ rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real ?_
  intro h
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted) rfl
    (sineQuadraticResonanceSample Real.pi) (0 : ℝ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, sineQuadraticResonanceSample]
  · have H : Continuous (fun x => Real.sin (Real.pi / 2 + x)) := Real.continuous_sin.comp (continuous_const.add continuous_id)
    have h := H.continuousAt.eventually_const_lt (show 0 < (fun x => Real.sin (Real.pi / 2 + x)) 0 by norm_num [Real.sin_pi_div_two])
    filter_upwards [h] with x hp
    norm_num [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, FieldInterpretation.real, PowerExtension.real,
      DefinedWithPowers, evalWithPowers, Function.update, sineQuadraticResonanceSample, intValue?_eq_some_iff,
      RealPowerIsDefined, hp]
  · norm_num [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, FieldInterpretation.real, PowerExtension.real,
      DefinedWithPowers, evalWithPowers, Function.update, sineQuadraticResonanceSample, intValue?_eq_some_iff, Real.sin_pi_div_two,
      RealPowerIsDefined, Real.rpow_neg_one]

theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtZeroSlope_holds_real : rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtZeroSlope.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtZeroSlope, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env t
    rfl

/-- At `m = −1`, `A = 0`, `e = π/2`, and `b = f = C = 1`, the displayed divisor is zero on a regular source neighborhood. -/
theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted_not_holds_complex : ¬ rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted.HoldsForAllExponents .complex := by

  intro h
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted) rfl
    (sineQuadraticResonanceSample (Real.pi : ℂ)) (0 : ℂ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
      PowerExtension.complex, sineQuadraticResonanceSample]
  · have H : Continuous (fun x => (Complex.sin ((Real.pi : ℂ) / 2 + x)).re) := Complex.continuous_re.comp (Complex.continuous_sin.comp (continuous_const.add continuous_id))
    have h := H.continuousAt.eventually_const_lt (show 0 < (fun x => (Complex.sin ((Real.pi : ℂ) / 2 + x)).re) 0 by norm_num [Complex.sin_pi_div_two])
    filter_upwards [h] with x hp
    norm_num [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, FieldInterpretation.complex, PowerExtension.complex,
      HasValueOffCuts, evalWithPowers, Function.update, sineQuadraticResonanceSample, intValue?_eq_some_iff,
      PrincipalDomain.complex, Expr.variesWith, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Complex.mem_slitPlane_iff, hp]
  · norm_num [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, FieldInterpretation.complex, PowerExtension.complex,
      HasValueOffCuts, evalWithPowers, Function.update, sineQuadraticResonanceSample, intValue?_eq_some_iff, Complex.sin_pi_div_two,
      PrincipalDomain.complex, Expr.variesWith, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Complex.mem_slitPlane_iff, Complex.cpow_neg_one]

theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtZeroSlope_holds_complex : rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtZeroSlope, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env t
    rfl


theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne_holds_real : rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne.HoldsForAllExponents .real := by
  intro env hc t hF
  have hm : env "m" = -1 := by
    simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
  have hf : env "f" ≠ 0 := by
    simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.2
  have hb : env "b" ≠ 0 := by
    simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.2
  have hrel : env "A" * (env "m" + 2) + env "C" * (env "m" + 1) = 0 := by
    simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
  have hA : env "A" = 0 := by linear_combination hrel - env "A" * hm - env "C" * hm
  have hbf := mul_ne_zero hb hf
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · norm_num [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
      PowerExtension.real,  intValue?_eq_some_iff, hbf]
  · let u := env "e" + env "f" * t
    -- A variable-order source power excludes a zero base at every order.
    have hn : env "b" * Real.sin u ≠ 0 := by
      have hh := hF.self_of_nhds
      norm_num [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, DefinedWithPowers, evalWithPowers, Function.update_self, Function.update_of_ne,
        Function.update, Expr.closed,  FieldInterpretation.real, true_and, and_true, false_and, false_or] at hh
      exact ((InterpretationLaws.real).pow.ne_zero _ _ hh)
    have hS : Real.sin u ≠ 0 := (mul_ne_zero_iff.mp hn).2
    have hfun : (fun v : ℝ => evalWithPowers FieldInterpretation.real PowerExtension.real
        (Function.update env "x" v) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne.result) =
        fun v => -env "C" * (Real.cos (env "e" + env "f" * v) * (env "b" * env "f")⁻¹) := by
      funext v
      simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real, Real.rpow_neg_one]
    change HasDerivAt (fun v : ℝ => evalWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne.result)
      (evalWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" t) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm.body) t
    rw [hfun]
    have hw : HasDerivAt (fun v => env "e" + env "f" * v) (env "f") t :=
      hasDerivAt_const_add_const_mul
    have hD := ((Real.hasDerivAt_cos (env "e" + env "f" * t)).comp t hw).mul_const ((env "b" * env "f")⁻¹)
    refine (hD.const_mul (-env "C")).congr_deriv ?_
    simp [u, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, evalWithPowers, Function.update, FieldInterpretation.real,
      PowerExtension.real, hm, hA, Real.rpow_neg_one, Real.rpow_natCast]
    exact sine_quadratic_resonance_value hb hf hS

theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne_holds_complex : rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne.HoldsForAllExponents .complex := by
  intro env hc t hF
  have hm : env "m" = -1 := by
    simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
  have hf : env "f" ≠ 0 := by
    simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.2
  have hb : env "b" ≠ 0 := by
    simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.2
  have hrel : env "A" * (env "m" + 2) + env "C" * (env "m" + 1) = 0 := by
    simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
  have hA : env "A" = 0 := by linear_combination hrel - env "A" * hm - env "C" * hm
  have hbf := mul_ne_zero hb hf
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · norm_num [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, HasValueOffCuts, evalWithPowers, Function.update, FieldInterpretation.complex,
      PowerExtension.complex, PrincipalDomain.complex, Expr.variesWith, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, intValue?_eq_some_iff, hbf]
  · let u := env "e" + env "f" * t
    -- A variable-order source power excludes a zero base at every order.
    have hn : env "b" * Complex.sin u ≠ 0 := by
      have hh := hF.self_of_nhds
      norm_num [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, HasValueOffCuts, evalWithPowers, Function.update_self, Function.update_of_ne,
        Function.update, Expr.closed, PrincipalDomain.complex, Expr.variesWith, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, FieldInterpretation.complex, true_and, and_true, false_and, false_or] at hh
      exact ((InterpretationLaws.complex).pow.ne_zero _ _ hh)
    have hS : Complex.sin u ≠ 0 := (mul_ne_zero_iff.mp hn).2
    have hfun : (fun v : ℂ => evalWithPowers FieldInterpretation.complex PowerExtension.complex
        (Function.update env "x" v) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne.result) =
        fun v => -env "C" * (Complex.cos (env "e" + env "f" * v) * (env "b" * env "f")⁻¹) := by
      funext v
      simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne, evalWithPowers, Function.update, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_neg_one]
    change HasDerivAt (fun v : ℂ => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormAtOrderMinusOne.result)
      (evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" t) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm.body) t
    rw [hfun]
    have hw : HasDerivAt (fun v => env "e" + env "f" * v) (env "f") t :=
      hasDerivAt_const_add_const_mul
    have hD := ((Complex.hasDerivAt_cos (env "e" + env "f" * t)).comp t hw).mul_const ((env "b" * env "f")⁻¹)
    refine (hD.const_mul (-env "C")).congr_deriv ?_
    simp [u, rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm, evalWithPowers, Function.update, FieldInterpretation.complex,
      PowerExtension.complex, hm, hA, Complex.cpow_neg_one, Complex.cpow_natCast]
    exact sine_quadratic_resonance_value hb hf hS

end OSR.Rubi
