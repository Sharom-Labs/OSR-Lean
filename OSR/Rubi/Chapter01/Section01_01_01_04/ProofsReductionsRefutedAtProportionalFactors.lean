module

public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.Toolkit.UndefinedWrittenResult
import OSR.FractionalPower.RealCounterexample

@[expose] public section

/-!
# Printed inverses of a vanishing affine determinant

All affine factors in the source are `1 + x` at these samples. At zero
there is an open source neighborhood but the displayed result has a zero divisor.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private theorem affine_sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem affine_sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

/-- Proportional affine factors leave the printed result undefined over `ℝ`. -/
theorem rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction_not_holds_real :
    ¬ rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction
  let env : String → ℝ := fun s => if s = "n" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction, env]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction, env, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction_not_holds_complex :
    ¬ rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction
  let env : String → ℂ := fun s => if s = "n" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · norm_num [r, rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- Proportional affine factors leave the printed result undefined over `ℝ`. -/
theorem rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction_not_holds_real :
    ¬ rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction, env]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction, env, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction_not_holds_complex :
    ¬ rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction
  let env : String → ℂ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · norm_num [r, rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- Proportional affine factors leave the printed result undefined over `ℝ`. -/
theorem rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction
  let env : String → ℝ := fun s => if s = "n" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction, env]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction, env, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction
  let env : String → ℂ := fun s => if s = "n" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · norm_num [r, rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- Proportional affine factors leave the printed result undefined over `ℝ`. -/
theorem rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction, env]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction, env, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction
  let env : String → ℂ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction] at hi
    subst i; rfl
  · norm_num [r, rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

end OSR.Rubi
