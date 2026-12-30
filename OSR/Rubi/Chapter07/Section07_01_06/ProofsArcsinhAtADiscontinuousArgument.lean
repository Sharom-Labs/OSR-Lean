module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules017To018
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules019To021AndUnreleasedRule021
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.UndefinedSharedResidual
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section ArcsinhJump

/-- The source has a value for the total function `u(0)=0`, `u(x)=1` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_01_06Rule017ArcsinhOfFunctionReduction_not_holds_real :
    ¬ rubi07_01_06Rule017ArcsinhOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_01_06Rule017ArcsinhOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) 1
  have hE := withPointJump_admits hB 0 1
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_01_06Rule017ArcsinhOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi07_01_06Rule017ArcsinhOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_01_06Rule017ArcsinhOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_01_06Rule017ArcsinhOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_01_06Rule017ArcsinhOfFunctionReduction.integrals[0]) (by simp [rubi07_01_06Rule017ArcsinhOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi07_01_06Rule017ArcsinhOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_01_06Rule017ArcsinhOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.real,         FieldInterpretation.fnDefined,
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
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ 1 by norm_num)
    norm_num [rubi07_01_06Rule017ArcsinhOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.real,       FieldInterpretation.fnDefined,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=0`, `u(x)=1` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction_not_holds_real :
    ¬ rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) 1
  have hE := withPointJump_admits hB 0 1
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.integrals[0]) (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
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
      norm_num [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.real,         FieldInterpretation.fnDefined, hp, add_comm (1 : ℝ),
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
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ 1 by norm_num)
    norm_num [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.real,       FieldInterpretation.fnDefined,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=0`, `u(x)=1` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
private theorem arcsinh_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) 1
  have hE := withPointJump_admits hB 0 1
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.integrals[1]) (by simp [rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts] at hj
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
      norm_num [rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts, E, withPointJump, pointJump, hv, FieldInterpretation.real,         FieldInterpretation.fnDefined,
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
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ 1 by norm_num)
    norm_num [rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts, E, withPointJump, hdom, hdiff, FieldInterpretation.real,       FieldInterpretation.fnDefined,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- With `u(0)=0, u(x)=1 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts_not_holds_real :
    ¬ rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.heads .real :=
  arcsinh_shared_not_holds_real _

/-- With `u(0)=0, u(x)=1 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts_not_holds_real :
    ¬ rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts.heads .real := by
  simpa only [CalculusRule.HoldsForAllExponentsWithHeads, CalculusRule.HoldsOffAllCutsWithHeads,
    CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts.heads, rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.heads, rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts, rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts] using
    arcsinh_shared_not_holds_real rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts.result

/-- The source has a value for the total function `u(0)=0`, `u(x)=1` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_01_06Rule017ArcsinhOfFunctionReduction_not_holds_complex :
    ¬ rubi07_01_06Rule017ArcsinhOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_01_06Rule017ArcsinhOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) 1
  have hE := withPointJump_admits hB 0 1
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_01_06Rule017ArcsinhOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi07_01_06Rule017ArcsinhOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_01_06Rule017ArcsinhOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_01_06Rule017ArcsinhOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_01_06Rule017ArcsinhOfFunctionReduction.integrals[0]) (by simp [rubi07_01_06Rule017ArcsinhOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi07_01_06Rule017ArcsinhOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi07_01_06Rule017ArcsinhOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.complex,         FieldInterpretation.fnDefined,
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
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ 1 by norm_num)
    norm_num [rubi07_01_06Rule017ArcsinhOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.complex,       FieldInterpretation.fnDefined,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=0`, `u(x)=1` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
theorem rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction_not_holds_complex :
    ¬ rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.HoldsForAllExponentsWithHeads rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) 1
  have hE := withPointJump_admits hB 0 1
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.integrals[0]) (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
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
      norm_num [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, E, withPointJump, pointJump, hv, FieldInterpretation.complex,         FieldInterpretation.fnDefined, hp, add_comm (1 : ℝ),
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
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ 1 by norm_num)
    norm_num [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, E, withPointJump, hdom, hdiff, FieldInterpretation.complex,       FieldInterpretation.fnDefined,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- The source has a value for the total function `u(0)=0`, `u(x)=1` for `x≠0`.
The residual still calls `diff[u]` at zero. -/
private theorem arcsinh_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) 1
  have hE := withPointJump_admits hB 0 1
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.integrals[1]) (by simp [rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts] at hj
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
      norm_num [rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts, E, withPointJump, pointJump, hv, FieldInterpretation.complex,         FieldInterpretation.fnDefined,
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
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ 1 by norm_num)
    norm_num [rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts, E, withPointJump, hdom, hdiff, FieldInterpretation.complex,       FieldInterpretation.fnDefined,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere,
    DefinedSomewhereWithPowers, Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]

/-- With `u(0)=0, u(x)=1 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts_not_holds_complex :
    ¬ rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.heads .complex :=
  arcsinh_shared_not_holds_complex _

/-- With `u(0)=0, u(x)=1 for x≠0` and `v=1`, the second written residual calls `diff[u]` at zero. -/
theorem rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts_not_holds_complex :
    ¬ rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts.heads .complex := by
  simpa only [CalculusRule.HoldsForAllExponentsWithHeads, CalculusRule.HoldsOffAllCutsWithHeads,
    CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts.heads, rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts.heads, rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts, rubi07_01_06Rule019FunctionTimesLinearInArcsinhOfFunctionByParts] using
    arcsinh_shared_not_holds_complex rubi07_01_06UnreleasedRule021FunctionTimesLinearInArcsinhOfFunctionByParts.result

end ArcsinhJump

end OSR.Rubi
