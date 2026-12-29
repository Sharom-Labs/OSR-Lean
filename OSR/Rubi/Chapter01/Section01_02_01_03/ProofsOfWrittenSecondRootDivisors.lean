module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Both affine factors share the quadratic roots

The first affine root has already been matched. The second may match too,
so the coefficient dividing by its mismatch is not defined. The witnesses
use a regular source neighborhood of `x = 2`.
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

/-- The written rule under its original selectors. -/
def rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:70"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 2))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -(5 / 2)
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · real_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -(5 / 2)
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env]
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (2 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · complex_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env]

/-- The order `p = -1` separately makes the written result undefined, with the root divisor nonzero. -/
theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted_not_holds_real_at_reciprocal_order :
    ¬ rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 1 else if s = "n" then -1
    else if s = "p" then -1 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 3 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 3 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 3 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · real_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The order `p = -1` separately makes the written result undefined, with the root divisor nonzero. -/
theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex_at_reciprocal_order :
    ¬ rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 1 else if s = "n" then -1
    else if s = "p" then -1 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 3 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env]
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 3 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (3 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · complex_defined [r, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, env]

/-- The written rule under its original selectors. -/
def rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:138"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .rat (.var "n"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env]
    exact ⟨1, by norm_num⟩
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (2 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, env]

/-- The written rule under its original selectors. -/
def rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:76"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "n"),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env]
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (2 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env]

/-- The written rule under its original selectors. -/
def rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:79"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
      .gt (.int (-1)) (.var "n"),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env]
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (2 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env]

end OSR.Rubi
