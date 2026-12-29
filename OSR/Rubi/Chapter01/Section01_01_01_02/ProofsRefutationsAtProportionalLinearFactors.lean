module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The printed determinant inverses require nonproportional affine factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private theorem affine_sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- Both affine factors are `1+x`. The source is defined around zero, but the printed
partial fraction coefficient divides by their zero determinant. -/
theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansion_not_holds_real :
    ¬ rubi01_01_01_02Rule015OneOverTwoLinearsExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_01_02Rule015OneOverTwoLinearsExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_02Rule015OneOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_01_02Rule015OneOverTwoLinearsExpansion]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_02Rule015OneOverTwoLinearsExpansion, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_02Rule015OneOverTwoLinearsExpansion]

/-- The same proportional factors leave a zero divisor with complex principal values. -/
theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansion_not_holds_complex :
    ¬ rubi01_01_01_02Rule015OneOverTwoLinearsExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_02Rule015OneOverTwoLinearsExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_02Rule015OneOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_01_01_02Rule015OneOverTwoLinearsExpansion, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, evalWithPowers]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_02Rule015OneOverTwoLinearsExpansion, HasValueOffCuts, evalWithPowers,
      intValue?_eq_some_iff, FieldInterpretation.complex, Function.update, hn, mul_ne_zero hn hn]
  · intro Φ
    norm_num [r, rubi01_01_01_02Rule015OneOverTwoLinearsExpansion, HasValueOffCuts, evalWithPowers,
      intValue?_eq_some_iff, FieldInterpretation.complex, PrincipalDomain.complex,
      PowerExtension.complex, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, assignmentWithIntegralValues, Function.update]

/-- The release's six tests, without the determinant guard already present
in the catalogue's proved statement. Neither term of the formula is changed. -/
def rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted : CalculusRule :=
  { rubi01_01_01_02Rule016TwoLinearPowersClosedForm with
    id := rubi01_01_01_02Rule016TwoLinearPowersClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:16"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
      .ne (.var "m") (.int (-1)), .ne (.var "b") (.int 0), .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0), .ne (.var "n") (.int 0)] }

/-- With m = 1 and n = −3 the source is regular at zero, but the
proportional affine factors make the printed coefficient singular. -/
theorem rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "n" then -3 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted, rubi01_01_01_02Rule016TwoLinearPowersClosedForm, env]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted, rubi01_01_01_02Rule016TwoLinearPowersClosedForm, env, hv, hv.ne']
  · real_defined [r, rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted, rubi01_01_01_02Rule016TwoLinearPowersClosedForm, env]

/-- The proportional factors also make the release's complex result singular. -/
theorem rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "n" then -3 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · norm_num [r, rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted, rubi01_01_01_02Rule016TwoLinearPowersClosedForm, env, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex]
  · filter_upwards [affine_sample_complex] with v hv
    norm_num [r, rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted, rubi01_01_01_02Rule016TwoLinearPowersClosedForm, env, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, Function.update, intValue?_eq_some_iff, Expr.variesWith, Expr.varList,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, hv]
  · norm_num [r, rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted, rubi01_01_01_02Rule016TwoLinearPowersClosedForm, env, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, Function.update, intValue?_eq_some_iff, Expr.variesWith, Expr.varList,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex]

private theorem negative_half_not_integer : ¬ ∃ k : ℤ, -(1 / 2 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have h : (2 : ℝ) * k = -1 := by linarith
  have h' : 2 * k = (-1 : ℤ) := by exact_mod_cast h
  omega

/-- With m = −2 and n = −1/2, proportional positive factors meet the printed tests;
its reduction coefficient still divides by zero. -/
theorem rubi01_01_01_02Rule020TwoLinearPowersReduction_not_holds_real :
    ¬ rubi01_01_01_02Rule020TwoLinearPowersReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_01_02Rule020TwoLinearPowersReduction
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -(1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_02Rule020TwoLinearPowersReduction] at hi
    subst i; rfl
  · intro c hc
    simp only [r, rubi01_01_01_02Rule020TwoLinearPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      real_defined [env, FieldInterpretation.real, intValue?_eq_some_iff, negative_half_not_integer]
    exact ⟨(-1 / 2 : ℚ), by norm_num⟩
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_02Rule020TwoLinearPowersReduction, env, hv, FieldInterpretation.real]
  · intro Φ
    real_defined [r, rubi01_01_01_02Rule020TwoLinearPowersReduction, env]

/-- The same parameters also refute the complex principal-value reduction. -/
theorem rubi01_01_01_02Rule020TwoLinearPowersReduction_not_holds_complex :
    ¬ rubi01_01_01_02Rule020TwoLinearPowersReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_02Rule020TwoLinearPowersReduction
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -(1 / 2) else 1
  have hhalf : ¬ ∃ k : ℤ, -(1 / 2 : ℂ) = k := by
    rintro ⟨k, hk⟩
    exact negative_half_not_integer ⟨k, by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re hk⟩
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_02Rule020TwoLinearPowersReduction] at hi
    subst i; rfl
  · intro c hc
    simp only [r, rubi01_01_01_02Rule020TwoLinearPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, hhalf, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
    exact ⟨(-1 / 2 : ℚ), by norm_num⟩
  · filter_upwards [affine_sample_complex] with v hv
    norm_num [r, rubi01_01_01_02Rule020TwoLinearPowersReduction, env, HasValueOffCuts, evalWithPowers, Function.update, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, FieldInterpretation.complex,
      PowerExtension.complex, hv]
  · intro Φ
    norm_num [r, rubi01_01_01_02Rule020TwoLinearPowersReduction, env, HasValueOffCuts, evalWithPowers, Function.update, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, FieldInterpretation.complex,
      PrincipalDomain.complex, intValue?_eq_some_iff, PowerExtension.complex, assignmentWithIntegralValues]

/-- With m = −2 and n = −3, proportional positive factors meet the printed tests;
its reduction coefficient still divides by zero. -/
theorem rubi01_01_01_02Rule023TwoLinearPowersReduction_not_holds_real :
    ¬ rubi01_01_01_02Rule023TwoLinearPowersReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_01_02Rule023TwoLinearPowersReduction
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_02Rule023TwoLinearPowersReduction] at hi
    subst i; rfl
  · intro c hc
    simp only [r, rubi01_01_01_02Rule023TwoLinearPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      real_defined [env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_02Rule023TwoLinearPowersReduction, env, hv, FieldInterpretation.real]
  · intro Φ
    real_defined [r, rubi01_01_01_02Rule023TwoLinearPowersReduction, env]

/-- The same parameters also refute the complex principal-value reduction. -/
theorem rubi01_01_01_02Rule023TwoLinearPowersReduction_not_holds_complex :
    ¬ rubi01_01_01_02Rule023TwoLinearPowersReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_02Rule023TwoLinearPowersReduction
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_02Rule023TwoLinearPowersReduction] at hi
    subst i; rfl
  · intro c hc
    simp only [r, rubi01_01_01_02Rule023TwoLinearPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  · filter_upwards [affine_sample_complex] with v hv
    norm_num [r, rubi01_01_01_02Rule023TwoLinearPowersReduction, env, HasValueOffCuts, evalWithPowers, Function.update, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, FieldInterpretation.complex,
      PowerExtension.complex, hv]
  · intro Φ
    norm_num [r, rubi01_01_01_02Rule023TwoLinearPowersReduction, env, HasValueOffCuts, evalWithPowers, Function.update, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, FieldInterpretation.complex,
      PrincipalDomain.complex, intValue?_eq_some_iff, PowerExtension.complex, assignmentWithIntegralValues]

/-- At x = 0 the identical affine radicands both equal 1. The written
substitution sends this regular source point to the residual pole u = 1. -/
theorem rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution_not_holds_complex :
    ¬ rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl (fun _ => 1) (0 : ℂ)
    ?_ ?_ (r.integrals.head (by decide)) (by simp [r, rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution]) ?_
  · norm_num [r, rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      PrincipalDomain.complex, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  · filter_upwards [affine_sample_complex] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    norm_num [r, rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
      ComplexFunctions.sqrt, hv, hn]
  · norm_num [r, rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution, HasValueOffCuts, Function.update, evalWithPowers, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
      substitutedValueAtWithPowers, ComplexFunctions.sqrt]

end OSR.Rubi
