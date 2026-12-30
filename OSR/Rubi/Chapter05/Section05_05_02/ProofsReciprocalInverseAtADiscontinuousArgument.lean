module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules019To022
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules023To024AndUnreleasedRules023To024
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.UndefinedSharedResidual
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
theorem rubi05_05_02Rule019ArcsecOfFunctionReduction_not_holds_real :
    ¬ rubi05_05_02Rule019ArcsecOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_05_02Rule019ArcsecOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule019ArcsecOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_05_02Rule019ArcsecOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_05_02Rule019ArcsecOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_05_02Rule019ArcsecOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_05_02Rule019ArcsecOfFunctionReduction.integrals[0]) (by simp [rubi05_05_02Rule019ArcsecOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_05_02Rule019ArcsecOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule019ArcsecOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule019ArcsecOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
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
theorem rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction_not_holds_real :
    ¬ rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.integrals[0]) (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < v + 1 := by
      have hnear : ∀ᶠ v : ℝ in 𝓝 0, -1 < v := Ioi_mem_nhds (by norm_num)
      exact hnear.mono fun v hv => by linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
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
private theorem arcsec_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.integrals[1]) (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts_not_holds_real :
    ¬ rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.heads .real :=
  arcsec_shared_not_holds_real rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts_not_holds_real :
    ¬ rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts.heads .real :=
  arcsec_shared_not_holds_real rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
theorem rubi05_05_02Rule020ArccscOfFunctionReduction_not_holds_real :
    ¬ rubi05_05_02Rule020ArccscOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_05_02Rule020ArccscOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule020ArccscOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_05_02Rule020ArccscOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_05_02Rule020ArccscOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_05_02Rule020ArccscOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_05_02Rule020ArccscOfFunctionReduction.integrals[0]) (by simp [rubi05_05_02Rule020ArccscOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_05_02Rule020ArccscOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule020ArccscOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule020ArccscOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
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
theorem rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction_not_holds_real :
    ¬ rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.integrals[0]) (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < v + 1 := by
      have hnear : ∀ᶠ v : ℝ in 𝓝 0, -1 < v := Ioi_mem_nhds (by norm_num)
      exact hnear.mono fun v hv => by linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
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
private theorem arccsc_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.integrals[1]) (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts_not_holds_real :
    ¬ rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.heads .real :=
  arccsc_shared_not_holds_real rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts_not_holds_real :
    ¬ rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts.heads .real :=
  arccsc_shared_not_holds_real rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
theorem rubi05_05_02Rule019ArcsecOfFunctionReduction_not_holds_complex :
    ¬ rubi05_05_02Rule019ArcsecOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_05_02Rule019ArcsecOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule019ArcsecOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_05_02Rule019ArcsecOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_05_02Rule019ArcsecOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_05_02Rule019ArcsecOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_05_02Rule019ArcsecOfFunctionReduction.integrals[0]) (by simp [rubi05_05_02Rule019ArcsecOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_05_02Rule019ArcsecOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule019ArcsecOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule019ArcsecOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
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
theorem rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction_not_holds_complex :
    ¬ rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.integrals[0]) (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 := by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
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
private theorem arcsec_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.integrals[1]) (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts_not_holds_complex :
    ¬ rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.heads .complex :=
  arcsec_shared_not_holds_complex rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts_not_holds_complex :
    ¬ rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts.heads .complex :=
  arcsec_shared_not_holds_complex rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
theorem rubi05_05_02Rule020ArccscOfFunctionReduction_not_holds_complex :
    ¬ rubi05_05_02Rule020ArccscOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_05_02Rule020ArccscOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule020ArccscOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_05_02Rule020ArccscOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_05_02Rule020ArccscOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_05_02Rule020ArccscOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_05_02Rule020ArccscOfFunctionReduction.integrals[0]) (by simp [rubi05_05_02Rule020ArccscOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_05_02Rule020ArccscOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule020ArccscOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule020ArccscOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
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
theorem rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction_not_holds_complex :
    ¬ rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.integrals[0]) (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 := by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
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
private theorem arccsc_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.integrals[1]) (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts_not_holds_complex :
    ¬ rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.heads .complex :=
  arccsc_shared_not_holds_complex rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts_not_holds_complex :
    ¬ rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts.heads .complex :=
  arccsc_shared_not_holds_complex rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts.result

end OSR.Rubi
