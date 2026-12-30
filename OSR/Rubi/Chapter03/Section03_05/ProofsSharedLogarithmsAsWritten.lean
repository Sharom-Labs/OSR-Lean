module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.UndefinedSharedResidual

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private noncomputable def jumpIn {K : Type} [NontriviallyNormedField K]
    (E : HeadInterpretation K) (name : String) : HeadInterpretation K :=
  { E with fn := fun s xs => if s = name then pointJump 2 3 (xs.headD 0) else 2
           fnDefined := fun _ _ => True }

private theorem jumpIn_admits {K : Type} [NontriviallyNormedField K] {E : HeadInterpretation K}
    {sel : HeadSemantics → Option (HeadMeaning K)} {hs : List HeadSemantics}
    (h : E.Admits sel hs) (name : String) : (jumpIn E name).Admits sel hs := by
  intro head hh m hm
  have hg := h head hh m hm
  cases m <;> exact hg

/-- At zero, `u` jumps from 2 to 3. The source logarithms have values, but the second integral differentiates the jump. -/
theorem rubi03_05Rule037FunctionTimesLogOfFunctionByParts_not_holds_real :
    ¬ rubi03_05Rule037FunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi03_05Rule037FunctionTimesLogOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := jumpIn B "u"
  have hE := jumpIn_admits hB "u"
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi03_05Rule037FunctionTimesLogOfFunctionByParts.HoldsOnDomain _ _ _ _ rubi03_05Rule037FunctionTimesLogOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := rubi03_05Rule037FunctionTimesLogOfFunctionByParts) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi03_05Rule037FunctionTimesLogOfFunctionByParts.integrals[1])
    (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByParts]) ?_ hD
  · intro i hi
    simp only [rubi03_05Rule037FunctionTimesLogOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi03_05Rule037FunctionTimesLogOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule037FunctionTimesLogOfFunctionByParts, E, jumpIn, FieldInterpretation.real, PowerExtension.realWithHeads,
        FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
        DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule037FunctionTimesLogOfFunctionByParts, E, jumpIn, FieldInterpretation.real, PowerExtension.realWithHeads,
      FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
      hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero, `u` jumps from 2 to 3. The source logarithms have values, but the second integral differentiates the jump. -/
theorem rubi03_05Rule037FunctionTimesLogOfFunctionByParts_not_holds_complex :
    ¬ rubi03_05Rule037FunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi03_05Rule037FunctionTimesLogOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := jumpIn B "u"
  have hE := jumpIn_admits hB "u"
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi03_05Rule037FunctionTimesLogOfFunctionByParts.HoldsOnDomain _ _ _ _ rubi03_05Rule037FunctionTimesLogOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := rubi03_05Rule037FunctionTimesLogOfFunctionByParts) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi03_05Rule037FunctionTimesLogOfFunctionByParts.integrals[1])
    (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByParts]) ?_ hD
  · intro i hi
    simp only [rubi03_05Rule037FunctionTimesLogOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi03_05Rule037FunctionTimesLogOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule037FunctionTimesLogOfFunctionByParts, E, jumpIn, FieldInterpretation.complex, PowerExtension.complexWithHeads,
        FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
        DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule037FunctionTimesLogOfFunctionByParts, E, jumpIn, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
      hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero, `u` jumps from 2 to 3. The source logarithms have values, but the second integral differentiates the jump. -/
theorem rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts_not_holds_real :
    ¬ rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.heads .real :=
  rubi03_05Rule037FunctionTimesLogOfFunctionByParts_not_holds_real

/-- At zero, `u` jumps from 2 to 3. The source logarithms have values, but the second integral differentiates the jump. -/
theorem rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts_not_holds_complex :
    ¬ rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.heads .complex :=
  rubi03_05Rule037FunctionTimesLogOfFunctionByParts_not_holds_complex

/-- At zero, `v` jumps from 2 to 3. The source logarithms have values, but the second integral differentiates the jump. -/
theorem rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts_not_holds_real :
    ¬ rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := jumpIn B "v"
  have hE := jumpIn_admits hB "v"
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.HoldsOnDomain _ _ _ _ rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts) rfl ?_
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.integrals[1])
    (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts]) ?_ hD
  · intro i hi
    simp only [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro c hc
    simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, E, jumpIn, FieldInterpretation.real, PowerExtension.realWithHeads,
        FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
        DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, E, jumpIn, FieldInterpretation.real, PowerExtension.realWithHeads,
      FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
      hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero, `v` jumps from 2 to 3. The source logarithms have values, but the second integral differentiates the jump. -/
theorem rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts_not_holds_complex :
    ¬ rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := jumpIn B "v"
  have hE := jumpIn_admits hB "v"
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.HoldsOnDomain _ _ _ _ rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.integrals[1])
    (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts]) ?_ hD
  · intro i hi
    simp only [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro c hc
    simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, E, jumpIn, FieldInterpretation.complex, PowerExtension.complexWithHeads,
        FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
        DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff, pointJump, hv]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, E, jumpIn, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
      hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

/-- At zero, `v` jumps from 2 to 3. The source logarithms have values, but the second integral differentiates the jump. -/
theorem rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts_not_holds_real :
    ¬ rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.heads .real :=
  rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts_not_holds_real

/-- At zero, `v` jumps from 2 to 3. The source logarithms have values, but the second integral differentiates the jump. -/
theorem rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts_not_holds_complex :
    ¬ rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.heads .complex :=
  rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts_not_holds_complex

private noncomputable def onLogCut (E : HeadInterpretation ℂ) : HeadInterpretation ℂ :=
  { E with fn := fun s xs => if s = "u" then xs.headD 0 else 0
           fnDefined := fun _ _ => True }

private theorem onLogCut_admits {E : HeadInterpretation ℂ}
    {sel : HeadSemantics → Option (HeadMeaning ℂ)} {hs : List HeadSemantics}
    (h : E.Admits sel hs) : (onLogCut E).Admits sel hs := by
  intro head hh m hm
  have hg := h head hh m hm
  cases m <;> exact hg

/-- With `u(z)=z` and `v(z)=0`, the written primitive jumps at `z=-1` even though both residuals have values. -/
theorem rubi03_05Rule038FunctionTimesLogOfFunctionByParts_cut_counterexample :
    ¬ rubi03_05Rule038FunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads
      rubi03_05Rule038FunctionTimesLogOfFunctionByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := onLogCut B
  have hE := onLogCut_admits hB
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule038FunctionTimesLogOfFunctionByParts.heads]) hE
  have rf := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule038FunctionTimesLogOfFunctionByParts.heads]) hE
  have hv := rd.val
  change ∀ f t, B.bind ⟨"calculus1", "diff"⟩ [f] [t] = deriv f t at hv
  let r := rubi03_05Rule038FunctionTimesLogOfFunctionByParts
  have hD := (h.2 E hE).2.2
  change r.HoldsOnDomain _ _ _ _ r.body at hD
  have hD := hD (fun _ => 1) ?_ (-1) ?_
  · let Φ (s : String) (z : ℂ) := if s = "I1" then 1 else -z
    have hΦ := hD Φ ?_
    · have hC := hΦ.2.2.continuousAt
      have hC' : ContinuousAt (fun z : ℂ => Complex.log z + z) (-1) := by
        simpa [r, rubi03_05Rule038FunctionTimesLogOfFunctionByParts, Φ, E, onLogCut,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, evalWithPowers,
          evalArgumentsWithPowers, assignmentWithIntegralValues] using hC
      apply OSR.CalculusAudit.not_continuousAt_log_of_neg_real (z := (-1 : ℂ)) (by norm_num) (by norm_num)
      have he : (fun z : ℂ => Complex.log z + z) - id = Complex.log := by ext z; simp
      simpa only [he] using hC'.sub continuousAt_id
    · intro i hi
      simp only [r, rubi03_05Rule038FunctionTimesLogOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simpa [Φ, r, rubi03_05Rule038FunctionTimesLogOfFunctionByParts, E, onLogCut,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, evalWithPowers,
          evalArgumentsWithPowers] using hasDerivAt_const (-1 : ℂ) (1 : ℂ)
      · have hn := (hasDerivAt_id' (-1 : ℂ)).fun_neg
        simpa [Φ, r, rubi03_05Rule038FunctionTimesLogOfFunctionByParts, E, onLogCut,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, evalWithPowers,
          evalArgumentsWithPowers, assignmentWithIntegralValues, hv, evalBodies, evalBodiesAsFunctions,
          eval, evalArguments, deriv_id'', PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_neg_one] using hn
  · intro c hc
    simp only [r, rubi03_05Rule038FunctionTimesLogOfFunctionByParts, List.mem_singleton] at hc
    subst c
    -- The argument is the identity function, so the original differentiability test holds globally.
    refine ⟨trivial, ⟨?_, trivial⟩, ?_⟩
    · exact ⟨0, by simp [HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
        evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, E, onLogCut]⟩
    · apply (rf _).2
      intro z _
      exact differentiableAt_id
  · filter_upwards [continuousAt_id.eventually_ne (show (-1 : ℂ) ≠ 0 by norm_num)] with z hz
    change z ≠ 0 at hz
    simp [r, rubi03_05Rule038FunctionTimesLogOfFunctionByParts, E, onLogCut,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, HasValueOffCuts,
      ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, Function.update, PrincipalDomain.complex, hz]

/-- With `u(z)=z` and `v(z)=0`, the written primitive jumps at `z=-1` even though both residuals have values. -/
theorem rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts_cut_counterexample :
    ¬ rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads
      rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.heads .complex :=
  rubi03_05Rule038FunctionTimesLogOfFunctionByParts_cut_counterexample

end OSR.Rubi
