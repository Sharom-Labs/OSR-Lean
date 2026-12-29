module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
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

private theorem base_0_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < v :=
  (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex : ∀ᶠ v in 𝓝 (1 : ℂ), v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_1_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 1 + v :=
  (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written formula and its original mathematical selectors. -/
def rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReduction with
    id := rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m:12"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReduction, env]
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReduction, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction with
    id := rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:11"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.int (-1)) (.var "p"),
      .ne (.var "g") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction, env]
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReduction with
    id := rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:25"
    conditions := [.gt (.int (-1)) (.var "p"),
      .ne (.var "g") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReduction, env]
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReduction, env]

end OSR.Rubi
