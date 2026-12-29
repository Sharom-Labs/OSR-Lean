module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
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
def rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction with
    id := rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:19"
    conditions := [.or (.gt (.int (-1)) (.var "n")) (.eq (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)),
      .or (.gt (.int (-1)) (.var "n")) (.ne (.var "n") (.int (-1))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "n" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + 2 * v :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [affine_real, h2] with v hv h2
    real_defined [r, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h2, h2.ne', Real.sqrt_pos.2 h2]
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "n" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, env]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + 2 * v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [affine_complex, h2] with v hv h2
    complex_defined [r, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction with
    id := rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:56"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f"))) (.int 0),
      .int (.var "m"),
      .gt (.int (-1)) (.var "m"),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, (Real.rpow_pos_of_pos hv (1 / 3)).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero, Complex.cpow_ne_zero_iff, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:18"
    conditions := [.or (.gt (.int (-1)) (.var "n")) (.eq (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)),
      .or (.gt (.int (-1)) (.var "n")) (.ne (.var "n") (.int (-1))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "n" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + 2 * v :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [affine_real, h2] with v hv h2
    real_defined [r, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h2, h2.ne', Real.sqrt_pos.2 h2]
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "n" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, env]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + 2 * v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [affine_complex, h2] with v hv h2
    complex_defined [r, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, env]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction with
    id := rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:49"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f"))) (.int 0),
      .int (.var "m"),
      .gt (.int (-1)) (.var "m"),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, (Real.rpow_pos_of_pos hv (1 / 3)).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, env]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero, Complex.cpow_ne_zero_iff, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, env]

end OSR.Rubi
