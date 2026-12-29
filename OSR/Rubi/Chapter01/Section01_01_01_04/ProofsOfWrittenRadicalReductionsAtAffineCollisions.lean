module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules017To036WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules025To042WithPowersOfLinear
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Coincident affine factors in the written reductions

The source is regular at `0`, although a written determinant is zero.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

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

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction with
    id := rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:24"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .gt (.int (-1)) (.var "m"),
      .ne (.var "b") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "h") (.int 0),
      .ne (.var "d") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction with
    id := rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:33"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .ge (.int (-2)) (.var "m"),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction with
    id := rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:39"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .ge (.int (-2)) (.var "m"),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction with
    id := rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:24"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .gt (.int (-1)) (.var "m"),
      .ne (.var "b") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "h") (.int 0),
      .ne (.var "d") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction with
    id := rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:32"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .ge (.int (-2)) (.var "m"),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction with
    id := rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:37"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .ge (.int (-2)) (.var "m"),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Version4_16Rule037LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env]

end OSR.Rubi
