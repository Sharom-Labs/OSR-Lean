module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules022To023
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules024To026AndUnreleasedRule026
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.JumpNoAntiderivative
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

private theorem arcosh_two_ne_arcosh_three : Real.arcosh 2 ≠ Real.arcosh 3 := by
  intro h
  have he := congrArg Real.cosh h
  rw [Real.cosh_arcosh (by norm_num), Real.cosh_arcosh (by norm_num)] at he
  norm_num at he

private theorem no_real_antiderivative_at_arccosh_spike {f g G : ℝ → ℝ}
    (hG : ∀ᶠ v in 𝓝 0, HasDerivAt G (g v) v) (hfg : f =ᶠ[𝓝[>] 0] g)
    (h0 : f 0 - g 0 = Real.arcosh 2 - Real.arcosh 3) :
    ¬∃ F : ℝ → ℝ, ∀ᶠ v in 𝓝 0, HasDerivAt F (f v) v := by
  rintro ⟨F, hF⟩
  exact arcosh_two_ne_arcosh_three <| sub_eq_zero.mp <| h0.symm.trans <|
    sub_eq_zero.mpr (eq_derivative_of_agree_right_real hF hG hfg)

/-- The unrestricted written source can be defined locally without admitting any local real primitive. -/
theorem rubi07_02_06Rule022ArccoshOfFunctionReduction_no_local_antiderivative_real :
    ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ), E.Admits HeadSemantics.real rubi07_02_06Rule022ArccoshOfFunctionReduction.heads ∧
      (CoverageReading.real E).SourceAt rubi07_02_06Rule022ArccoshOfFunctionReduction env t ∧
      ¬∃ F : ℝ → ℝ, ∀ᶠ v in 𝓝 t, HasDerivAt F
        (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" v) rubi07_02_06Rule022ArccoshOfFunctionReduction.body) v := by
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi07_02_06Rule022ArccoshOfFunctionReduction.heads
    (by simp [rubi07_02_06Rule022ArccoshOfFunctionReduction.heads, AllHeadsHaveMeaning, Heads.derivative])
  let E := withPointJump B (2 : ℝ) 3
  let f := fun v : ℝ => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
    (PowerExtension.realWithHeads E) (Function.update (fun _ => 1) "x" v) rubi07_02_06Rule022ArccoshOfFunctionReduction.body
  refine ⟨E, fun _ => 1, 0, withPointJump_admits hB 2 3, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp only [rubi07_02_06Rule022ArccoshOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
  · exact .of_forall fun v => by
      by_cases hv : v = 0 <;> jump_values [CoverageReading.real, rubi07_02_06Rule022ArccoshOfFunctionReduction, E, pointJump, hv, FieldInterpretation.real]
  · refine no_real_antiderivative_at_arccosh_spike (f := f) (g := fun _ => Real.arcosh 3)
      (.of_forall fun v => (hasDerivAt_id v).const_mul (Real.arcosh 3) |>.congr_deriv (by simp)) ?_ ?_
    · filter_upwards [show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin] with v hv
      jump_values [f, rubi07_02_06Rule022ArccoshOfFunctionReduction, E, pointJump, hv.ne', FieldInterpretation.real]
    · jump_values [f, rubi07_02_06Rule022ArccoshOfFunctionReduction, E, pointJump, FieldInterpretation.real]

/-- The unrestricted written source can be defined locally without admitting any local real primitive. -/
theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction_no_local_antiderivative_real :
    ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ), E.Admits HeadSemantics.real rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.heads ∧
      (CoverageReading.real E).SourceAt rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction env t ∧
      ¬∃ F : ℝ → ℝ, ∀ᶠ v in 𝓝 t, HasDerivAt F
        (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" v) rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body) v := by
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.heads
    (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.heads, AllHeadsHaveMeaning, Heads.derivative])
  let E := withPointJump B (2 : ℝ) 3
  let f := fun v : ℝ => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
    (PowerExtension.realWithHeads E) (Function.update (fun _ => 1) "x" v) rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body
  refine ⟨E, fun _ => 1, 0, withPointJump_admits hB 2 3, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp only [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> jump_values [CoverageReading.real, FieldInterpretation.real]
  · have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop).eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hp] with v hp
    by_cases hv : v = 0 <;> jump_values [CoverageReading.real, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, E, pointJump, hv, FieldInterpretation.real, hp]
  · let g := fun v : ℝ => (1 + v) * (1 + Real.arcosh 3)
    have hG : ∀ᶠ v : ℝ in 𝓝 0, HasDerivAt (fun v => (1 + Real.arcosh 3) * (1 + v)^2 / 2) (g v) v := by
      exact .of_forall fun v => (((hasDerivAt_id v).const_add 1).pow 2 |>.const_mul (1 + Real.arcosh 3) |>.div_const 2).congr_deriv (by dsimp [g]; ring)
    refine no_real_antiderivative_at_arccosh_spike (f := f) hG ?_ ?_
    · filter_upwards [show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin] with v hv
      jump_values [f, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, E, pointJump, hv.ne', FieldInterpretation.real, g, Real.rpow_one]
    · jump_values [f, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, E, pointJump, FieldInterpretation.real, g, Real.rpow_one]

end OSR.Rubi
