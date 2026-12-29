module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Vanishing divisors in written reductions

The source stays regular on a neighborhood of the witness.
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

private theorem base_0_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v :=
  (show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_1_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + 2 * v + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:73"
    conditions := [.gt (.int (-1)) (.var "p"),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:75"
    conditions := [.ne (.var "m") (.int (-1)),
      .or (.or (.gt (.int (-1)) (.var "m")) (.int (.var "p"))) (.int (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))),
      .or (.or (.gt (.int (-1)) (.var "m")) (.int (.var "p"))) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction, env]

end OSR.Rubi
