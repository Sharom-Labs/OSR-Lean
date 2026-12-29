module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The written results when the first and third affine factors coincide

The first and third affine factors are `1 + x`. The second is `1 + 2 x`
except in the balanced closed forms, where all three are `1 + x`.
The affine determinant in the written formula is zero, but the source is regular near `0`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v := by
  have h : ContinuousAt (fun v : ℝ => 1 + 2 * v) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 2 * v) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The written reduction under its original selectors. -/
def rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule067ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule067ThreeLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:67"
    conditions := [.ne (.var "m") (.int (-1)),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0),
      .int (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)),
      .gt (.int 0) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -2 else if s = "p" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Rule067ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Rule067ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Rule067ThreeLinearPowersReduction, env, Function.update, hu, hv, hu.ne', hv.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Rule067ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -2 else if s = "p" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Rule067ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Rule067ThreeLinearPowersReduction, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Rule067ThreeLinearPowersReduction, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Rule067ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Rule067ThreeLinearPowersReduction, env]

/-- The written reduction under its original selectors. -/
def rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:21"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
      .gt (.var "n") (.int 0),
      .ne (.var "m") (.int (-1)),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "p" then -1 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction, env, Function.update, hu, hv, hu.ne', hv.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "p" then -1 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction, env]

/-- The written closed form under its original selectors. -/
def rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm with
    id := rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:22"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3)) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "f")) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.app2 .add (.var "p") (.int 1)))) (.int 0),
      .ne (.var "m") (.int (-1)),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm, env, Function.update, hu, hv, hu.ne', hv.ne']
  · real_defined [r, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · complex_defined [r, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · complex_defined [r, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm, env]

/-- The written reduction under its original selectors. -/
def rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:23"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3)) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env, Function.update, hu, hv, hu.ne', hv.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env]

/-- The written reduction under its original selectors. -/
def rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:59"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)),
      .gt (.int 0) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)),
      .ne (.var "m") (.int (-1)),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -2 else if s = "p" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction, env, Function.update, hu, hv, hu.ne', hv.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -2 else if s = "p" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction, env]

/-- Both affine determinants are nonzero, but `m = -1` makes the written order divisor zero. -/
theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted_not_holds_real_at_reciprocal_order :
    ¬ rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" ∨ s = "n" ∨ s = "p" then -1
    else if s = "d" then 2 else if s = "e" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · have h : ContinuousAt (fun v : ℝ => 2 + v) 0 := by fun_prop
    have hw : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 2 + v := h.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [affine_real, sample_real, hw] with v hu hv hw
    real_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env, Function.update, hu, hv, hw, hu.ne', hv.ne', hw.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine determinants are nonzero, but `m = -1` makes the written order divisor zero. -/
theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted_not_holds_complex_at_reciprocal_order :
    ¬ rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" ∨ s = "n" ∨ s = "p" then -1
    else if s = "d" then 2 else if s = "e" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env]
  · have h : ContinuousAt (fun v : ℂ => 2 + v) 0 := by fun_prop
    have hw : ∀ᶠ v in 𝓝 (0 : ℂ), (2 + v) ∈ Complex.slitPlane := h.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [affine_complex, sample_complex, hw] with v hu hv hw
    complex_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env, hu, hv, hw, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hw]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, env]

end OSR.Rubi
