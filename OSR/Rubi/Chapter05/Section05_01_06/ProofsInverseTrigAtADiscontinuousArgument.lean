module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules038To041
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules042To043AndUnreleasedRules042To043
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.UndefinedSharedResidual
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
theorem rubi05_01_06Rule038ArcsinOfFunctionReduction_not_holds_real :
    ¬ rubi05_01_06Rule038ArcsinOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_01_06Rule038ArcsinOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule038ArcsinOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_01_06Rule038ArcsinOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_01_06Rule038ArcsinOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_01_06Rule038ArcsinOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_01_06Rule038ArcsinOfFunctionReduction.integrals[0]) (by simp [rubi05_01_06Rule038ArcsinOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_01_06Rule038ArcsinOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule038ArcsinOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule038ArcsinOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
theorem rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction_not_holds_real :
    ¬ rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.integrals[0]) (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < v + 1 := by
      have hnear : ∀ᶠ v : ℝ in 𝓝 0, -1 < v := Ioi_mem_nhds (by norm_num)
      exact hnear.mono fun v hv => by linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
private theorem arcsin_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.integrals[1]) (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts_not_holds_real :
    ¬ rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.heads .real :=
  arcsin_shared_not_holds_real rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts_not_holds_real :
    ¬ rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.heads .real :=
  arcsin_shared_not_holds_real rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
theorem rubi05_01_06Rule039ArccosOfFunctionReduction_not_holds_real :
    ¬ rubi05_01_06Rule039ArccosOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_01_06Rule039ArccosOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule039ArccosOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_01_06Rule039ArccosOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_01_06Rule039ArccosOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_01_06Rule039ArccosOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_01_06Rule039ArccosOfFunctionReduction.integrals[0]) (by simp [rubi05_01_06Rule039ArccosOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_01_06Rule039ArccosOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule039ArccosOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule039ArccosOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
theorem rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction_not_holds_real :
    ¬ rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.integrals[0]) (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < v + 1 := by
      have hnear : ∀ᶠ v : ℝ in 𝓝 0, -1 < v := Ioi_mem_nhds (by norm_num)
      exact hnear.mono fun v hv => by linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
private theorem arccos_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℝ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.integrals[1]) (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (0 : ℝ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts, E, withPointJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts_not_holds_real :
    ¬ rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.heads .real :=
  arccos_shared_not_holds_real rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts_not_holds_real :
    ¬ rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.heads .real :=
  arccos_shared_not_holds_real rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
theorem rubi05_01_06Rule038ArcsinOfFunctionReduction_not_holds_complex :
    ¬ rubi05_01_06Rule038ArcsinOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_01_06Rule038ArcsinOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule038ArcsinOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_01_06Rule038ArcsinOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_01_06Rule038ArcsinOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_01_06Rule038ArcsinOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_01_06Rule038ArcsinOfFunctionReduction.integrals[0]) (by simp [rubi05_01_06Rule038ArcsinOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_01_06Rule038ArcsinOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule038ArcsinOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule038ArcsinOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
theorem rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction_not_holds_complex :
    ¬ rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.integrals[0]) (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 := by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
private theorem arcsin_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.integrals[1]) (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts_not_holds_complex :
    ¬ rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.heads .complex :=
  arcsin_shared_not_holds_complex rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts_not_holds_complex :
    ¬ rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.heads .complex :=
  arcsin_shared_not_holds_complex rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
theorem rubi05_01_06Rule039ArccosOfFunctionReduction_not_holds_complex :
    ¬ rubi05_01_06Rule039ArccosOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_01_06Rule039ArccosOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule039ArccosOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_01_06Rule039ArccosOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_01_06Rule039ArccosOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_01_06Rule039ArccosOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_01_06Rule039ArccosOfFunctionReduction.integrals[0]) (by simp [rubi05_01_06Rule039ArccosOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_01_06Rule039ArccosOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule039ArccosOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule039ArccosOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
theorem rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction_not_holds_complex :
    ¬ rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.integrals[0]) (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction]) ?_ hD
  · intro c hc
    simp only [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 0 < v.re + 1 := by
      have hnear := Complex.continuous_re.continuousAt (x := 0).eventually
        (Ioi_mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by norm_num))
      exact hnear.mono fun v hv => by change -1 < v.re at hv; linarith
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv, hp, add_comm (1 : ℝ)]
  · classical
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`u(0)=0`, `u(x)=1/2` for `x≠0`. -/
private theorem arccos_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (0 : ℂ) (1/2)
  have hE := withPointJump_admits hB 0 (1/2)
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.integrals[1]) (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    norm_num [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation]
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (0 : ℂ) ≠ (1/2) by norm_num)
    norm_num [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts, E, withPointJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts_not_holds_complex :
    ¬ rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.heads .complex :=
  arccos_shared_not_holds_complex rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.result

/-- The derivative of the same point jump is undefined in the second residual. -/
theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts_not_holds_complex :
    ¬ rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.heads .complex :=
  arccos_shared_not_holds_complex rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.result

end OSR.Rubi
