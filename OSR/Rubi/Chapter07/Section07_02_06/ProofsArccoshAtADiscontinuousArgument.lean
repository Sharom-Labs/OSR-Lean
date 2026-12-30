module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules022To023
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules024To026AndUnreleasedRule026
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.UndefinedSharedResidual
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! The written arccosh reductions require a derivative of the supplied function. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local macro "jump_values" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, withPointJump, FieldInterpretation.fnDefined, evalWithPowers,
    evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    evalBodiesOffCuts, eval, evalArguments, Expr.args, DefinedSomewhere, DefinedSomewhereWithPowers,
    Defined, DefinedArguments, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Function.update, assignmentWithIntegralValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.complexWithHeads,
    Expr.closed, PrincipalDomain.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff])

/-- Take `u(0)=2`, `u(z)=3` elsewhere; the source has a value, but `diff[u]` at zero does not. -/
theorem rubi07_02_06Rule022ArccoshOfFunctionReduction_not_holds_real :
    ¬ (rubi07_02_06Rule022ArccoshOfFunctionReduction).HoldsForAllExponentsWithHeads rubi07_02_06Rule022ArccoshOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06Rule022ArccoshOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change (rubi07_02_06Rule022ArccoshOfFunctionReduction).HoldsOnDomain _ _ _ _ rubi07_02_06Rule022ArccoshOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_02_06Rule022ArccoshOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_02_06Rule022ArccoshOfFunctionReduction.integrals[0]) (by simp [rubi07_02_06Rule022ArccoshOfFunctionReduction]) ?_ hD
  · intro cond hcond
    simp only [rubi07_02_06Rule022ArccoshOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hcond

  · refine .of_forall fun v => ?_
    by_cases hv : v = 0 <;> jump_values [rubi07_02_06Rule022ArccoshOfFunctionReduction, E, pointJump, hv, FieldInterpretation.real]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 3 by norm_num)
    jump_values [rubi07_02_06Rule022ArccoshOfFunctionReduction, E, hdom, hdiff, FieldInterpretation.real]

/-- Take `u(0)=2`, `u(z)=3` elsewhere; the source has a value, but `diff[u]` at zero does not. -/
theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction_not_holds_real :
    ¬ (rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction).HoldsForAllExponentsWithHeads rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change (rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction).HoldsOnDomain _ _ _ _ rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.integrals[0]) (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction]) ?_ hD
  · intro cond hcond
    simp only [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hcond
    rcases hcond with rfl | rfl | rfl | rfl <;> jump_values [FieldInterpretation.real]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop).eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;> jump_values [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, E, pointJump, hv, FieldInterpretation.real, hp]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 3 by norm_num)
    jump_values [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, E, hdom, hdiff, FieldInterpretation.real]

/-- Take `u(0)=2`, `u(z)=3` elsewhere; the source has a value, but `diff[u]` at zero does not. -/
private theorem arccosh_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℝ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.integrals[1]) (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts]) ?_ hD
  · intro i hi
    change i ∈ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.integrals at hi
    simp only [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro cond hcond
    simp only [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hcond
    obtain rfl := hcond
    jump_values [FieldInterpretation.real]
  · refine .of_forall fun v => ?_
    by_cases hv : v = 0 <;> jump_values [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, E, pointJump, hv, FieldInterpretation.real]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 3 by norm_num)
    jump_values [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, E, hdom, hdiff, FieldInterpretation.real]

/-- At zero the argument jumps from 2 to 3, so the second residual has no derivative value. -/
theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts_not_holds_real :
    ¬ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.heads .real :=
  arccosh_shared_not_holds_real _

/-- At zero the argument jumps from 2 to 3, so the second residual has no derivative value. -/
theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts_not_holds_real :
    ¬ rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.heads .real :=
  arccosh_shared_not_holds_real _

/-- Take `u(0)=2`, `u(z)=3` elsewhere; the source has a value, but `diff[u]` at zero does not. -/
theorem rubi07_02_06Rule022ArccoshOfFunctionReduction_not_holds_complex :
    ¬ (rubi07_02_06Rule022ArccoshOfFunctionReduction).HoldsForAllExponentsWithHeads rubi07_02_06Rule022ArccoshOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule022ArccoshOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change (rubi07_02_06Rule022ArccoshOfFunctionReduction).HoldsOnDomain _ _ _ _ rubi07_02_06Rule022ArccoshOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_02_06Rule022ArccoshOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_02_06Rule022ArccoshOfFunctionReduction.integrals[0]) (by simp [rubi07_02_06Rule022ArccoshOfFunctionReduction]) ?_ hD
  · intro cond hcond
    simp only [rubi07_02_06Rule022ArccoshOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hcond

  · refine .of_forall fun v => ?_
    by_cases hv : v = 0 <;> jump_values [rubi07_02_06Rule022ArccoshOfFunctionReduction, E, pointJump, hv, FieldInterpretation.complex]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 3 by norm_num)
    jump_values [rubi07_02_06Rule022ArccoshOfFunctionReduction, E, hdom, hdiff, FieldInterpretation.complex]

/-- Take `u(0)=2`, `u(z)=3` elsewhere; the source has a value, but `diff[u]` at zero does not. -/
theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction_not_holds_complex :
    ¬ (rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction).HoldsForAllExponentsWithHeads rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change (rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction).HoldsOnDomain _ _ _ _ rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.integrals[0]) (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction]) ?_ hD
  · intro cond hcond
    simp only [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hcond
    rcases hcond with rfl | rfl | rfl | rfl <;> jump_values [FieldInterpretation.complex]
  · have hp : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 0 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;> jump_values [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, E, pointJump, hv, FieldInterpretation.complex]
    exact .inl (by simpa [Complex.mem_slitPlane_iff] using hp)
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 3 by norm_num)
    jump_values [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, E, hdom, hdiff, FieldInterpretation.complex]

/-- Take `u(0)=2`, `u(z)=3` elsewhere; the source has a value, but `diff[u]` at zero does not. -/
private theorem arccosh_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withPointJump B (2 : ℂ) 3
  have hE := withPointJump_admits hB 2 3
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.integrals[1]) (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts]) ?_ hD
  · intro i hi
    change i ∈ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.integrals at hi
    simp only [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro cond hcond
    simp only [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hcond
    obtain rfl := hcond
    jump_values [FieldInterpretation.complex]
  · refine .of_forall fun v => ?_
    by_cases hv : v = 0 <;> jump_values [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, E, pointJump, hv, FieldInterpretation.complex]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 3 by norm_num)
    jump_values [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, E, hdom, hdiff, FieldInterpretation.complex]

/-- At zero the argument jumps from 2 to 3, so the second residual has no derivative value. -/
theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts_not_holds_complex :
    ¬ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.heads .complex :=
  arccosh_shared_not_holds_complex _

/-- At zero the argument jumps from 2 to 3, so the second residual has no derivative value. -/
theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts_not_holds_complex :
    ¬ rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.HoldsForAllExponentsWithHeads rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.heads .complex :=
  arccosh_shared_not_holds_complex _

end OSR.Rubi
