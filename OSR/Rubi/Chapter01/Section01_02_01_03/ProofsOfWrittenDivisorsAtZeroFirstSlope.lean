module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written divisions at zero first slope

The witnesses satisfy the release selectors. The source is regular around zero, but the displayed divisor vanishes.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.normSq_apply, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_chart_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_chart_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The literal release tests, without nonzero guards added for the affine pattern. -/
def rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 2))) (.int 0)] }

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -(1 / 2)
    else if s = "n" then -(5 / 2) else if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_chart_real] with v hv
    real_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne', (Real.sqrt_pos.2 hv).ne']
  · real_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -(1 / 2)
    else if s = "n" then -(5 / 2) else if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, Complex.cpow_natCast]
  · filter_upwards [affine_chart_complex] with v hv
    complex_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · complex_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, Complex.cpow_natCast]

/-- The literal release tests, without nonzero guards added for the affine pattern. -/
def rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .rat (.var "n")] }

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 3 / 2
    else if s = "n" then 1 else if s = "p" then -(3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [affine_chart_real] with v hv
    real_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne', (Real.sqrt_pos.2 hv).ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 3 / 2
    else if s = "n" then 1 else if s = "p" then -(3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]
    exact ⟨1, by norm_num⟩
  · filter_upwards [affine_chart_complex] with v hv
    complex_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]

/-- The literal release tests, without nonzero guards added for the affine pattern. -/
def rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "n"),
      .int (.app2 .mul (.int 2) (.var "p"))] }

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -(1 / 2)
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_chart_real] with v hv
    real_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne', (Real.sqrt_pos.2 hv).ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -(1 / 2)
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]
  · filter_upwards [affine_chart_complex] with v hv
    complex_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]

/-- The literal release tests, without nonzero guards added for the affine pattern. -/
def rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
      .gt (.int (-1)) (.var "n"),
      .int (.app2 .mul (.int 2) (.var "p"))] }

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_chart_real] with v hv
    real_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne', (Real.sqrt_pos.2 hv).ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]
  · filter_upwards [affine_chart_complex] with v hv
    complex_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]

/-- The literal release tests, without nonzero guards added for the affine pattern. -/
def rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
      .ge (.var "n") (.int (-1)),
      .int (.app2 .mul (.int 2) (.var "p"))] }

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 5 / 2
    else if s = "n" then -(1 / 2) else if s = "p" then -(3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_chart_real] with v hv
    real_defined [r, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne', (Real.sqrt_pos.2 hv).ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 5 / 2
    else if s = "n" then -(1 / 2) else if s = "p" then -(3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]
  · filter_upwards [affine_chart_complex] with v hv
    complex_defined [r, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]

/-- The literal release tests, without nonzero guards added for the affine pattern. -/
def rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction with
    id := "integration.rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten"
    excluded := []
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .gt (.int (-1)) (.var "m")] }

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" ∨ s = "g" then 0 else if s = "m" then -2
    else if s = "n" then 1 else if s = "p" then 1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_chart_real] with v hv
    real_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne', (Real.sqrt_pos.2 hv).ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" ∨ s = "g" then 0 else if s = "m" then -2
    else if s = "n" then 1 else if s = "p" then 1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env, Complex.cpow_natCast]
  · filter_upwards [affine_chart_complex] with v hv
    complex_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsWritten, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env, Complex.cpow_natCast]

end OSR.Rubi
