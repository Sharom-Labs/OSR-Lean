module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The written reductions with a repeated affine factor

The first two affine factors are `1 + x`; the third is `1 + 2 x`.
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
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_01_01_03Rule033ThreeLinearPowersReduction_not_holds_real :
    ¬ rubi01_01_01_03Rule033ThreeLinearPowersReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule033ThreeLinearPowersReduction
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "f" then 2 else if s = "g" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule033ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Rule033ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_01_01_03Rule033ThreeLinearPowersReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule033ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_01_01_03Rule033ThreeLinearPowersReduction_not_holds_complex :
    ¬ rubi01_01_01_03Rule033ThreeLinearPowersReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule033ThreeLinearPowersReduction
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "f" then 2 else if s = "g" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule033ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Rule033ThreeLinearPowersReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_01_03Rule033ThreeLinearPowersReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Rule033ThreeLinearPowersReduction, env]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_01_01_03Rule034ThreeLinearPowersReduction_not_holds_real :
    ¬ rubi01_01_01_03Rule034ThreeLinearPowersReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule034ThreeLinearPowersReduction
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "f" then 2 else if s = "g" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule034ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Rule034ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_01_01_03Rule034ThreeLinearPowersReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule034ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_01_01_03Rule034ThreeLinearPowersReduction_not_holds_complex :
    ¬ rubi01_01_01_03Rule034ThreeLinearPowersReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule034ThreeLinearPowersReduction
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "f" then 2 else if s = "g" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule034ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Rule034ThreeLinearPowersReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_01_03Rule034ThreeLinearPowersReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Rule034ThreeLinearPowersReduction, env]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "f" then 2 else if s = "g" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "f" then 2 else if s = "g" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction, env]

end OSR.Rubi
