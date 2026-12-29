module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules017To036WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules025To042WithPowersOfLinear
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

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
theorem rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion_not_holds_real :
    ¬ rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion_not_holds_complex :
    ¬ rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion
  let env : String → ℂ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- Proportional affine factors leave the printed result undefined over `ℝ`. -/
theorem rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion_not_holds_real :
    ¬ rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion, env]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion, env, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion_not_holds_complex :
    ¬ rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- Proportional affine factors leave the printed result undefined over `ℝ`. -/
theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion
  let env : String → ℂ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- Proportional affine factors leave the printed result undefined over `ℝ`. -/
theorem rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion, env]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion, env, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- With all affine factors equal to `1+x`, the principal radicals are regular
near zero and the displayed result still divides by a zero determinant. -/
theorem rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion_not_holds_complex :
    ¬ rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    have hs : (1 + v) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl hn)
    have hp : (1 + v) ^ (3 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl hn)
    have h := mul_ne_zero (mul_ne_zero (mul_ne_zero hp hs) hs) hs
    norm_num [r, rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
      ComplexFunctions.sqrt, hv, div_eq_mul_inv] at h ⊢
    exact Or.inl h
  · intro Φ
    norm_num [r, rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- With all affine factors equal to `1+x`, the principal radicals are regular
near zero and the displayed result still divides by a zero determinant. -/
theorem rubi01_01_01_04Version4_16Rule031OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule031OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule031OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule031OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_04Version4_16Rule031OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    have hs : (1 + v) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl hn)
    have hp : (1 + v) ^ (3 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl hn)
    have h := mul_ne_zero (mul_ne_zero (mul_ne_zero hp hs) hs) hs
    norm_num [r, rubi01_01_01_04Version4_16Rule031OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
      ComplexFunctions.sqrt, hv, div_eq_mul_inv] at h ⊢
    exact Or.inl h
  · intro Φ
    norm_num [r, rubi01_01_01_04Version4_16Rule031OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

end OSR.Rubi
