module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.UndefinedSharedResidual
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Jump in `v`, a positive constant for `w`, and unit weight `u`. -/
private noncomputable def withLogProductJump {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (E : HeadInterpretation 𝕜) (a b : 𝕜) : HeadInterpretation 𝕜 :=
  { E with
    fn := fun s xs => if s = "v" then pointJump a b (xs.headD 0) else if s = "w" then 2 else 1
    fnDefined := fun _ _ => True }

private theorem withLogProductJump_admits {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {E : HeadInterpretation 𝕜} {sel : HeadSemantics → Option (HeadMeaning 𝕜)}
    {hs : List HeadSemantics} (h : E.Admits sel hs) (a b : 𝕜) : (withLogProductJump E a b).Admits sel hs := by
  intro head hh m hm
  have hg := h head hh m hm
  cases m <;> exact hg

/-- At zero the source has a value, but the residual differentiates the jump
`v(0)=2`, `v(x)=4` for `x≠0`. -/
theorem rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction_not_holds_real :
    ¬ rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withLogProductJump B (2 : ℝ) 4
  have hE := withLogProductJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction, E, withLogProductJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction, E, withLogProductJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`v(0)=2`, `v(x)=4` for `x≠0`. -/
theorem rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction_not_holds_complex :
    ¬ rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withLogProductJump B (2 : ℂ) 4
  have hE := withLogProductJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction, E, withLogProductJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction, E, withLogProductJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`v(0)=2`, `v(x)=4` for `x≠0`. -/
private theorem arctan_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withLogProductJump B (2 : ℝ) 4
  have hE := withLogProductJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.integrals[1]) (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts] at hj
    rcases hj with rfl | rfl | rfl <;> rfl
  · intro c hc
    simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, E, withLogProductJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, E, withLogProductJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The printed residual still differentiates the same point jump. -/
theorem rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts_not_holds_real :
    ¬ rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.heads .real :=
  arctan_shared_not_holds_real rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.result

/-- The printed residual still differentiates the same point jump. -/
theorem rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts_not_holds_real :
    ¬ rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.heads .real :=
  arctan_shared_not_holds_real rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`v(0)=2`, `v(x)=4` for `x≠0`. -/
private theorem arctan_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withLogProductJump B (2 : ℂ) 4
  have hE := withLogProductJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.integrals[1]) (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts] at hj
    rcases hj with rfl | rfl | rfl <;> rfl
  · intro c hc
    simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, E, withLogProductJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, E, withLogProductJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The printed residual still differentiates the same point jump. -/
theorem rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts_not_holds_complex :
    ¬ rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.heads .complex :=
  arctan_shared_not_holds_complex rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.result

/-- The printed residual still differentiates the same point jump. -/
theorem rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts_not_holds_complex :
    ¬ rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.heads .complex :=
  arctan_shared_not_holds_complex rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`v(0)=2`, `v(x)=4` for `x≠0`. -/
theorem rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction_not_holds_real :
    ¬ rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withLogProductJump B (2 : ℝ) 4
  have hE := withLogProductJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction, E, withLogProductJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction, E, withLogProductJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`v(0)=2`, `v(x)=4` for `x≠0`. -/
theorem rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction_not_holds_complex :
    ¬ rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withLogProductJump B (2 : ℂ) 4
  have hE := withLogProductJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.integrals[0]) (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction, E, withLogProductJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · classical
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction, E, withLogProductJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero the source has a value, but the residual differentiates the jump
`v(0)=2`, `v(x)=4` for `x≠0`. -/
private theorem arccot_shared_not_holds_real (result : Expr) :
    ¬ ({ rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withLogProductJump B (2 : ℝ) 4
  have hE := withLogProductJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change ({ rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.integrals[1]) (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts] at hj
    rcases hj with rfl | rfl | rfl <;> rfl
  · intro c hc
    simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, E, withLogProductJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, E, withLogProductJump, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The printed residual still differentiates the same point jump. -/
theorem rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts_not_holds_real :
    ¬ rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.heads .real :=
  arccot_shared_not_holds_real rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.result

/-- The printed residual still differentiates the same point jump. -/
theorem rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts_not_holds_real :
    ¬ rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.heads .real :=
  arccot_shared_not_holds_real rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.result

/-- At zero the source has a value, but the residual differentiates the jump
`v(0)=2`, `v(x)=4` for `x≠0`. -/
private theorem arccot_shared_not_holds_complex (result : Expr) :
    ¬ ({ rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with result }).HoldsForAllExponentsWithHeads rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := withLogProductJump B (2 : ℂ) 4
  have hE := withLogProductJump_admits hB 2 4
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change ({ rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with result }).HoldsOnDomain _ _ _ _ rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := { rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with result }) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.integrals[1]) (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts]) ?_ hD
  · intro j hj
    simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts] at hj
    rcases hj with rfl | rfl | rfl <;> rfl
  · intro c hc
    simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, E, withLogProductJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 4 by norm_num)
    norm_num [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, E, withLogProductJump, FieldInterpretation.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
        intValue?_eq_some_iff, Real.rpow_neg_one, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- The printed residual still differentiates the same point jump. -/
theorem rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts_not_holds_complex :
    ¬ rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.heads .complex :=
  arccot_shared_not_holds_complex rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.result

/-- The printed residual still differentiates the same point jump. -/
theorem rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts_not_holds_complex :
    ¬ rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.heads .complex :=
  arccot_shared_not_holds_complex rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.result

end OSR.Rubi
