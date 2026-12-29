module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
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
def rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:8"
    conditions := [.int (.var "m"),
      .gt (.int (-1)) (.var "m"),
      .gt (.var "n") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction, env, Function.update, hu, hv, hu.ne', hv.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction, env]

/-- The written reduction under its original selectors. -/
def rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:9"
    conditions := [.gt (.int (-1)) (.var "m"),
      .gt (.var "n") (.int 0),
      .int (.app2 .mul (.int 2) (.var "m")),
      .int (.app2 .mul (.int 2) (.var "n")),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction, env, Function.update, hu, hv, hu.ne', hv.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction, env]

/-- The written reduction under its original selectors. -/
def rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:14"
    conditions := [.ne (.var "m") (.int (-1)),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "h") (.int 0),
      .int (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)),
      .gt (.int 0) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -2 else if s = "p" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction, env, Function.update, hu, hv, hu.ne', hv.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -2 else if s = "p" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction, env]

/-- The written reduction under its original selectors. -/
def rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:8"
    conditions := [.int (.var "m"),
      .gt (.int (-1)) (.var "m"),
      .gt (.var "n") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction, env, Function.update, hu, hv, hu.ne', hv.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction, env]

/-- The written reduction under its original selectors. -/
def rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:9"
    conditions := [.gt (.int (-1)) (.var "m"),
      .gt (.var "n") (.int 0),
      .int (.app2 .mul (.int 2) (.var "m")),
      .int (.app2 .mul (.int 2) (.var "n")),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction, env, Function.update, hu, hv, hu.ne', hv.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction, env]

/-- The written reduction under its original selectors. -/
def rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:14"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)),
      .gt (.int 0) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)),
      .ne (.var "m") (.int (-1)),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -2 else if s = "p" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real, sample_real] with v hu hv
    real_defined [r, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction, env, Function.update, hu, hv, hu.ne', hv.ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- On a regular source neighborhood of zero, the literal affine divisor is zero. -/
theorem rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -2 else if s = "p" then -2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction, env]
  · filter_upwards [affine_complex, sample_complex] with v hu hv
    complex_defined [r, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction, env, hu, hv, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction, env]

end OSR.Rubi
