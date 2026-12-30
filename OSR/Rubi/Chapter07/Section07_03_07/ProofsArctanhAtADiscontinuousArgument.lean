module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules051To072AndUnreleasedRules071To072
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules069To070
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.UndefinedSharedResidual
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section ArctanhJump

/-- The source has a value for the total function `u(0)=0`, `u(x)=(1/2)` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule067ArctanhOfFunctionReduction_not_holds_real :
    ¬ rubi07_03_07Rule067ArctanhOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_03_07Rule067ArctanhOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule067ArctanhOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi07_03_07Rule067ArctanhOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_03_07Rule067ArctanhOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_07Rule067ArctanhOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_03_07Rule067ArctanhOfFunctionReduction.integrals[0]) (by simp [rubi07_03_07Rule067ArctanhOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi07_03_07Rule067ArctanhOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule067ArctanhOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.real,         FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ (1/2) by norm_num)
    norm_num [rubi07_03_07Rule067ArctanhOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.real,       FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=0`, `u(x)=(1/2)` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction_not_holds_real :
    ¬ rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.integrals[0]) (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [FieldInterpretation.real, evalWithPowers, evalArgumentsWithPowers, evalBodies,
      evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments,
      Expr.args, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Function.update, assignmentWithIntegralValues, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex,
      Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < v + 1 := by
      have hnear : ∀ᶠ v : ℝ in 𝓝 0, -1 < v := Ioi_mem_nhds (by norm_num)
      exact hnear.mono fun v hv => by linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.real,         FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply, hp, add_comm (1 : ℝ),
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ (1/2) by norm_num)
    norm_num [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.real,       FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=0`, `u(x)=(1/2)` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
private theorem arctanh_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.integrals[1]) (by simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [FieldInterpretation.real, evalWithPowers, evalArgumentsWithPowers, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments,
    Expr.args, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Function.update,
    assignmentWithIntegralValues, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts, E, withPointJump, pointJump, hv, FieldInterpretation.real,         FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ (1/2) by norm_num)
    norm_num [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts, E, withPointJump, hdom, hdiff, FieldInterpretation.real,       FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- With `u(0)=0, u(x)=1/2 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts_not_holds_real :
    ¬ rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.heads .real :=
  arctanh_shared_not_holds_real _

/-- With `u(0)=0, u(x)=1/2 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts_not_holds_real :
    ¬ rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.heads .real := by
  simpa only [CalculusRule.HoldsForAllExponentsWithHeads, CalculusRule.HoldsOffAllCutsWithHeads,
    CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.heads, rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.heads, rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts, rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts] using
    arctanh_shared_not_holds_real rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.result

/-- The source has a value for the total function `u(0)=2`, `u(x)=4` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule068ArccothOfFunctionReduction_not_holds_real :
    ¬ rubi07_03_07Rule068ArccothOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_03_07Rule068ArccothOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule068ArccothOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi07_03_07Rule068ArccothOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_03_07Rule068ArccothOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_07Rule068ArccothOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_03_07Rule068ArccothOfFunctionReduction.integrals[0]) (by simp [rubi07_03_07Rule068ArccothOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi07_03_07Rule068ArccothOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule068ArccothOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.real,         FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi07_03_07Rule068ArccothOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.real,       FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=2`, `u(x)=4` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction_not_holds_real :
    ¬ rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.integrals[0]) (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [FieldInterpretation.real, evalWithPowers, evalArgumentsWithPowers, evalBodies,
      evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments,
      Expr.args, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Function.update, assignmentWithIntegralValues, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex,
      Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < v + 1 := by
      have hnear : ∀ᶠ v : ℝ in 𝓝 0, -1 < v := Ioi_mem_nhds (by norm_num)
      exact hnear.mono fun v hv => by linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.real,         FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hp, add_comm (1 : ℝ),
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.real,       FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=2`, `u(x)=4` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
private theorem arccoth_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.integrals[1]) (by simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [FieldInterpretation.real, evalWithPowers, evalArgumentsWithPowers, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments,
    Expr.args, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Function.update,
    assignmentWithIntegralValues, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts, E, withPointJump, pointJump, hv, FieldInterpretation.real,         FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts, E, withPointJump, hdom, hdiff, FieldInterpretation.real,       FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- With `u(0)=2, u(x)=4 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts_not_holds_real :
    ¬ rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.heads .real :=
  arccoth_shared_not_holds_real _

/-- With `u(0)=2, u(x)=4 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts_not_holds_real :
    ¬ rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.heads .real := by
  simpa only [CalculusRule.HoldsForAllExponentsWithHeads, CalculusRule.HoldsOffAllCutsWithHeads,
    CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.heads, rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.heads, rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts, rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts] using
    arccoth_shared_not_holds_real rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.result

/-- The source has a value for the total function `u(0)=0`, `u(x)=(1/2)` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule067ArctanhOfFunctionReduction_not_holds_complex :
    ¬ rubi07_03_07Rule067ArctanhOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_03_07Rule067ArctanhOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule067ArctanhOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi07_03_07Rule067ArctanhOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_03_07Rule067ArctanhOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_07Rule067ArctanhOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_03_07Rule067ArctanhOfFunctionReduction.integrals[0]) (by simp [rubi07_03_07Rule067ArctanhOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi07_03_07Rule067ArctanhOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule067ArctanhOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.complex,         FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ (1/2) by norm_num)
    norm_num [rubi07_03_07Rule067ArctanhOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.complex,       FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=0`, `u(x)=(1/2)` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction_not_holds_complex :
    ¬ rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.integrals[0]) (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [FieldInterpretation.complex, evalWithPowers, evalArgumentsWithPowers, evalBodies,
      evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments,
      Expr.args, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Function.update, assignmentWithIntegralValues, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex,
      Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 :=
      by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.complex,         FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply, hp, add_comm (1 : ℝ),
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ (1/2) by norm_num)
    norm_num [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.complex,       FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=0`, `u(x)=(1/2)` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
private theorem arctanh_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.integrals[1]) (by simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [FieldInterpretation.complex, evalWithPowers, evalArgumentsWithPowers, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments,
    Expr.args, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Function.update,
    assignmentWithIntegralValues, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts, E, withPointJump, pointJump, hv, FieldInterpretation.complex,         FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ (1/2) by norm_num)
    norm_num [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts, E, withPointJump, hdom, hdiff, FieldInterpretation.complex,       FieldInterpretation.fnDefined, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- With `u(0)=0, u(x)=1/2 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts_not_holds_complex :
    ¬ rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.heads .complex :=
  arctanh_shared_not_holds_complex _

/-- With `u(0)=0, u(x)=1/2 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts_not_holds_complex :
    ¬ rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.heads .complex := by
  simpa only [CalculusRule.HoldsForAllExponentsWithHeads, CalculusRule.HoldsOffAllCutsWithHeads,
    CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.heads, rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.heads, rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts, rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts] using
    arctanh_shared_not_holds_complex rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.result

/-- The source has a value for the total function `u(0)=2`, `u(x)=4` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule068ArccothOfFunctionReduction_not_holds_complex :
    ¬ rubi07_03_07Rule068ArccothOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_03_07Rule068ArccothOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule068ArccothOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi07_03_07Rule068ArccothOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_03_07Rule068ArccothOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_07Rule068ArccothOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_03_07Rule068ArccothOfFunctionReduction.integrals[0]) (by simp [rubi07_03_07Rule068ArccothOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi07_03_07Rule068ArccothOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule068ArccothOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.complex,         FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi07_03_07Rule068ArccothOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.complex,       FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=2`, `u(x)=4` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction_not_holds_complex :
    ¬ rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.integrals[0]) (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [FieldInterpretation.complex, evalWithPowers, evalArgumentsWithPowers, evalBodies,
      evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments,
      Expr.args, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Function.update, assignmentWithIntegralValues, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex,
      Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 :=
      by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.complex,         FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hp, add_comm (1 : ℝ),
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.complex,       FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=2`, `u(x)=4` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
private theorem arccoth_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 4
  have hE := withPointJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.integrals[1]) (by simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [FieldInterpretation.complex, evalWithPowers, evalArgumentsWithPowers, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments,
    Expr.args, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Function.update,
    assignmentWithIntegralValues, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts, E, withPointJump, pointJump, hv, FieldInterpretation.complex,         FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts, E, withPointJump, hdom, hdiff, FieldInterpretation.complex,       FieldInterpretation.fnDefined, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- With `u(0)=2, u(x)=4 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts_not_holds_complex :
    ¬ rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.heads .complex :=
  arccoth_shared_not_holds_complex _

/-- With `u(0)=2, u(x)=4 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts_not_holds_complex :
    ¬ rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.heads .complex := by
  simpa only [CalculusRule.HoldsForAllExponentsWithHeads, CalculusRule.HoldsOffAllCutsWithHeads,
    CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.heads, rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.heads, rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts, rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts] using
    arccoth_shared_not_holds_complex rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.result

end ArctanhJump

end OSR.Rubi
