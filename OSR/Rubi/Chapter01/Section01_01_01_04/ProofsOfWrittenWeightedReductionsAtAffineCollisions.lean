module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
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
def rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction with
    id := rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:3"
    conditions := [.gt (.int (-1)) (.var "m"),
      .gt (.int (-1)) (.var "n"),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction with
    id := rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:4"
    conditions := [.or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)),
      .or (.gt (.int (-2)) (.var "m")) (.ge (.var "n") (.int (-2))),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction with
    id := rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:3"
    conditions := [.gt (.int (-1)) (.var "m"),
      .gt (.int (-1)) (.var "n"),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction with
    id := rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:4"
    conditions := [.or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)),
      .or (.gt (.int (-2)) (.var "m")) (.ge (.var "n") (.int (-2))),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "h") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReductionAsPrinted, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, env]

end OSR.Rubi
