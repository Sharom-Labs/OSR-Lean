module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The written reductions at a common root

The factors `1 + x` and `1 + 3 x + 2 x²` share a root at `-1`.
The resultant in the written formula is zero, but the source is regular near `0`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 3 * v + 2 * v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 3 * v + 2 * v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 3 * v + 2 * v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 3 * v + 2 * v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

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

/-- The written reduction with its original selectors. -/
def rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction with
    id := rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:49"
    conditions := [.int (.var "m"),
      .gt (.int (-1)) (.var "m"),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction with
    id := rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:51"
    conditions := [.gt (.int (-1)) (.var "m"),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsPrinted, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:60"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
      .gt (.var "p") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -4 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -4 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env]

end OSR.Rubi
