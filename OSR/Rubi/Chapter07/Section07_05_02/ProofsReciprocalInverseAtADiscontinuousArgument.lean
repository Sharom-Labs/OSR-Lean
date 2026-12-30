module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules033To036
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules037To038AndUnreleasedRules035To036
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.UndefinedSharedResidual
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=1/2`, `u(x)=1/4` for `x≠0`. -/
theorem rubi07_05_02Rule033ArcsechOfFunctionReduction_not_holds_real :
    ¬ rubi07_05_02Rule033ArcsechOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_05_02Rule033ArcsechOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B ((1/2) : ℝ) (1/4)
  have hE := withPointJump_admits hB (1/2) (1/4)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule033ArcsechOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi07_05_02Rule033ArcsechOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_05_02Rule033ArcsechOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_05_02Rule033ArcsechOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_05_02Rule033ArcsechOfFunctionReduction.integrals[0]) (by simp [rubi07_05_02Rule033ArcsechOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi07_05_02Rule033ArcsechOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_05_02Rule033ArcsechOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show ((1/2) : ℝ) ≠ (1/4) by norm_num)
    norm_num [rubi07_05_02Rule033ArcsechOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=1/2`, `u(x)=1/4` for `x≠0`. -/
theorem rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction_not_holds_real :
    ¬ rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B ((1/2) : ℝ) (1/4)
  have hE := withPointJump_admits hB (1/2) (1/4)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.integrals[0]) (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < v + 1 := by
      have hnear : ∀ᶠ v : ℝ in 𝓝 0, -1 < v := Ioi_mem_nhds (by norm_num)
      exact hnear.mono fun v hv => by linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show ((1/2) : ℝ) ≠ (1/4) by norm_num)
    norm_num [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=1/2`, `u(x)=1/4` for `x≠0`. -/
private theorem arcsech_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B ((1/2) : ℝ) (1/4)
  have hE := withPointJump_admits hB (1/2) (1/4)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.integrals[1]) (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show ((1/2) : ℝ) ≠ (1/4) by norm_num)
    norm_num [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts_not_holds_real :
    ¬ rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.heads .real :=
  arcsech_shared_not_holds_real rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts_not_holds_real :
    ¬ rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts.heads .real :=
  arcsech_shared_not_holds_real rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=1/2`, `u(x)=1/4` for `x≠0`. -/
theorem rubi07_05_02Rule033ArcsechOfFunctionReduction_not_holds_complex :
    ¬ rubi07_05_02Rule033ArcsechOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_05_02Rule033ArcsechOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B ((1/2) : ℂ) (1/4)
  have hE := withPointJump_admits hB (1/2) (1/4)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule033ArcsechOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi07_05_02Rule033ArcsechOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_05_02Rule033ArcsechOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_05_02Rule033ArcsechOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_05_02Rule033ArcsechOfFunctionReduction.integrals[0]) (by simp [rubi07_05_02Rule033ArcsechOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi07_05_02Rule033ArcsechOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_05_02Rule033ArcsechOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show ((1/2) : ℂ) ≠ (1/4) by norm_num)
    norm_num [rubi07_05_02Rule033ArcsechOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=1/2`, `u(x)=1/4` for `x≠0`. -/
theorem rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction_not_holds_complex :
    ¬ rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B ((1/2) : ℂ) (1/4)
  have hE := withPointJump_admits hB (1/2) (1/4)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.integrals[0]) (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 := by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show ((1/2) : ℂ) ≠ (1/4) by norm_num)
    norm_num [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=1/2`, `u(x)=1/4` for `x≠0`. -/
private theorem arcsech_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B ((1/2) : ℂ) (1/4)
  have hE := withPointJump_admits hB (1/2) (1/4)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.integrals[1]) (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show ((1/2) : ℂ) ≠ (1/4) by norm_num)
    norm_num [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts_not_holds_complex :
    ¬ rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.heads .complex :=
  arcsech_shared_not_holds_complex rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts_not_holds_complex :
    ¬ rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts.heads .complex :=
  arcsech_shared_not_holds_complex rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
theorem rubi07_05_02Rule034ArccschOfFunctionReduction_not_holds_complex :
    ¬ rubi07_05_02Rule034ArccschOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_05_02Rule034ArccschOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule034ArccschOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi07_05_02Rule034ArccschOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_05_02Rule034ArccschOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_05_02Rule034ArccschOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_05_02Rule034ArccschOfFunctionReduction.integrals[0]) (by simp [rubi07_05_02Rule034ArccschOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi07_05_02Rule034ArccschOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_05_02Rule034ArccschOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi07_05_02Rule034ArccschOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
theorem rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction_not_holds_complex :
    ¬ rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction.integrals[0]) (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 := by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
private theorem arccsch_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.integrals[1]) (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts_not_holds_complex :
    ¬ rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.heads .complex :=
  arccsch_shared_not_holds_complex rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts_not_holds_complex :
    ¬ rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts.heads .complex :=
  arccsch_shared_not_holds_complex rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts.result

end OSR.Rubi
