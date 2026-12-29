module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules024To048
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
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

private theorem base_1_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + -(v ^ 2) :=
  (show ContinuousAt (fun v : ℝ => 1 + -(v ^ 2)) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + -(v ^ 2) ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + -(v ^ 2)) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written formula and its original mathematical selectors. -/
def rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction with
    id := rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:30"
    conditions := [.int (.var "n"),
      .gt (.int (-1)) (.var "n"),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then -1 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then -1 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction, env]
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction with
    id := rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:32"
    conditions := [.gt (.int (-1)) (.var "n"),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then -1 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then -1 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction, env]
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:41"
    conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then -1 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then -1 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule041LinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:55"
    conditions := [.gt (.int (-1)) (.var "p"),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then -1 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then -1 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:57"
    conditions := [.ne (.var "n") (.int (-1)),
      .or (.or (.gt (.int (-1)) (.var "n")) (.int (.var "p"))) (.int (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3))),
      .or (.or (.gt (.int (-1)) (.var "n")) (.int (.var "p"))) (.gt (.int 0) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3))),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then -1 else if s = "p" then -2 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then -1 else if s = "p" then -2 else if s = "n" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction, env]

end OSR.Rubi
