module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules071To072
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.UndefinedSharedResidual
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
theorem rubi05_03_07Rule069ArctanOfFunctionReduction_not_holds_real :
    ¬ rubi05_03_07Rule069ArctanOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule069ArctanOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule069ArctanOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_03_07Rule069ArctanOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule069ArctanOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule069ArctanOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_03_07Rule069ArctanOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule069ArctanOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_03_07Rule069ArctanOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule069ArctanOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule069ArctanOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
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
theorem rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction_not_holds_real :
    ¬ rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < v + 1 := by
      have hnear : ∀ᶠ v : ℝ in 𝓝 0, -1 < v := Ioi_mem_nhds (by norm_num)
      exact hnear.mono fun v hv => by linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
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
private theorem arctan_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.integrals[1]) (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts_not_holds_real :
    ¬ rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.heads .real :=
  arctan_shared_not_holds_real rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts_not_holds_real :
    ¬ rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.heads .real :=
  arctan_shared_not_holds_real rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
theorem rubi05_03_07Rule070ArccotOfFunctionReduction_not_holds_real :
    ¬ rubi05_03_07Rule070ArccotOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule070ArccotOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule070ArccotOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_03_07Rule070ArccotOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule070ArccotOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule070ArccotOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_03_07Rule070ArccotOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule070ArccotOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_03_07Rule070ArccotOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule070ArccotOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule070ArccotOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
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
theorem rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction_not_holds_real :
    ¬ rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < v + 1 := by
      have hnear : ∀ᶠ v : ℝ in 𝓝 0, -1 < v := Ioi_mem_nhds (by norm_num)
      exact hnear.mono fun v hv => by linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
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
private theorem arccot_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.integrals[1]) (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts_not_holds_real :
    ¬ rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.heads .real :=
  arccot_shared_not_holds_real rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts_not_holds_real :
    ¬ rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.heads .real :=
  arccot_shared_not_holds_real rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
theorem rubi05_03_07Rule069ArctanOfFunctionReduction_not_holds_complex :
    ¬ rubi05_03_07Rule069ArctanOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule069ArctanOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule069ArctanOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_03_07Rule069ArctanOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule069ArctanOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule069ArctanOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_03_07Rule069ArctanOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule069ArctanOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_03_07Rule069ArctanOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule069ArctanOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule069ArctanOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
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
theorem rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction_not_holds_complex :
    ¬ rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 := by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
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
private theorem arctan_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.integrals[1]) (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts_not_holds_complex :
    ¬ rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.heads .complex :=
  arctan_shared_not_holds_complex rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts_not_holds_complex :
    ¬ rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.heads .complex :=
  arctan_shared_not_holds_complex rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=2`, `u(x)=4` for `x≠0`. -/
theorem rubi05_03_07Rule070ArccotOfFunctionReduction_not_holds_complex :
    ¬ rubi05_03_07Rule070ArccotOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule070ArccotOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule070ArccotOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_03_07Rule070ArccotOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule070ArccotOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule070ArccotOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_03_07Rule070ArccotOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule070ArccotOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_03_07Rule070ArccotOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule070ArccotOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule070ArccotOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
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
theorem rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction_not_holds_complex :
    ¬ rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 := by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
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
private theorem arccot_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.integrals[1]) (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts_not_holds_complex :
    ¬ rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.heads .complex :=
  arccot_shared_not_holds_complex rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts_not_holds_complex :
    ¬ rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.heads .complex :=
  arccot_shared_not_holds_complex rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.result

end OSR.Rubi
