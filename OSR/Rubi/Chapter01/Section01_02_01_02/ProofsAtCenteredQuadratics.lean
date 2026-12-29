module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The printed formulas at a centered quadratic

At the sample quadratic `1 + 2 x + x²`, the integrand is regular near `0`.
The sample `d = e = c = 1`, `a = 1`, `b = 2` makes `b e − 2 c d = 0`.
The written divisor is then zero, independently of `x`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v + v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The written formula with just the release conditions. -/
def rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  {rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:27"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "m" then 2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv]
  · real_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "m" then 2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · complex_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env]

/-- The written formula with just the release conditions. -/
def rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:29"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .int (.var "m"),
      .gt (.int 0) (.var "m"),
      .eq (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -(1 / 2) else if s = "m" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -(1 / 2) else if s = "m" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, env]

/-- The written formula with just the release conditions. -/
def rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:36"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 0),
      .gt (.int 1) (.var "m"),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "m" then 1 / 2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "m" then 1 / 2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env]

/-- The written formula with just the release conditions. -/
def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:39"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int 0) (.var "m"),
      .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "m" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "m" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env]

end OSR.Rubi
