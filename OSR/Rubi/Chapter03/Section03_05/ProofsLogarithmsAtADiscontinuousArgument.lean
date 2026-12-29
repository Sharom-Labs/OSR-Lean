module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=3` for `x≠0`. -/
theorem rubi03_05Rule031LogOfFunctionReduction_not_holds_real :
    ¬ rubi03_05Rule031LogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi03_05Rule031LogOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule031LogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi03_05Rule031LogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi03_05Rule031LogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi03_05Rule031LogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi03_05Rule031LogOfFunctionReduction.integrals[0]) (by simp [rubi03_05Rule031LogOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi03_05Rule031LogOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule031LogOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule031LogOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]
/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=3` for `x≠0`. -/
theorem rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction_not_holds_real :
    ¬ rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.integrals[0]) (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < v + 1 := by
      have hnear : ∀ᶠ v : ℝ in 𝓝 0, -1 < v := Ioi_mem_nhds (by norm_num)
      exact hnear.mono fun v hv => by linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]
/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=3` for `x≠0`. -/
theorem rubi03_05Rule036ExpTimesLogOfFunctionReduction_not_holds_real :
    ¬ rubi03_05Rule036ExpTimesLogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi03_05Rule036ExpTimesLogOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule036ExpTimesLogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi03_05Rule036ExpTimesLogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi03_05Rule036ExpTimesLogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi03_05Rule036ExpTimesLogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi03_05Rule036ExpTimesLogOfFunctionReduction.integrals[0]) (by simp [rubi03_05Rule036ExpTimesLogOfFunctionReduction]) ?_ hD
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule036ExpTimesLogOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule036ExpTimesLogOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]
/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=3` for `x≠0`. -/
theorem rubi03_05Rule031LogOfFunctionReduction_not_holds_complex :
    ¬ rubi03_05Rule031LogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi03_05Rule031LogOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule031LogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi03_05Rule031LogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi03_05Rule031LogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi03_05Rule031LogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi03_05Rule031LogOfFunctionReduction.integrals[0]) (by simp [rubi03_05Rule031LogOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi03_05Rule031LogOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule031LogOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule031LogOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]
/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=3` for `x≠0`. -/
theorem rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction_not_holds_complex :
    ¬ rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.integrals[0]) (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 := by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]
/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=3` for `x≠0`. -/
theorem rubi03_05Rule036ExpTimesLogOfFunctionReduction_not_holds_complex :
    ¬ rubi03_05Rule036ExpTimesLogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi03_05Rule036ExpTimesLogOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule036ExpTimesLogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi03_05Rule036ExpTimesLogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi03_05Rule036ExpTimesLogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi03_05Rule036ExpTimesLogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi03_05Rule036ExpTimesLogOfFunctionReduction.integrals[0]) (by simp [rubi03_05Rule036ExpTimesLogOfFunctionReduction]) ?_ hD
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule036ExpTimesLogOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule036ExpTimesLogOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]
end OSR.Rubi
