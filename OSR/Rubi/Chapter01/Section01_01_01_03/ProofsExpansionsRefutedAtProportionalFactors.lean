module

public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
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

private theorem half_not_integer : ¬ ∃ k : ℤ, (1 / 2 : ℂ) = k := by
  rintro ⟨k, hk⟩
  have hr : (1 / 2 : ℝ) = k := by
    simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re hk
  have h : (2 : ℝ) * k = 1 := by linarith
  have h' : 2 * k = (1 : ℤ) := by exact_mod_cast h
  omega

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion_not_holds_complex :
    ¬ rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, half_not_integer]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion_not_holds_complex :
    ¬ rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, half_not_integer]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, half_not_integer]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

/-- Proportional affine factors leave the printed result undefined over `ℂ`. -/
theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, half_not_integer]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, env, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues]

end OSR.Rubi
