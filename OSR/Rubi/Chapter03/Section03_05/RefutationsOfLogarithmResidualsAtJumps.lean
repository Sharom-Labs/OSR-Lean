module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
import OSR.Toolkit.DiscontinuousFunctionWitness
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.UndefinedSharedResidual

@[expose] public noncomputable section

/-! The written logarithms have values even where a residual derivative is missing. -/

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

/-- With `Q = 1 + x + x²`, a jump of `u` from 2 to 3 at zero leaves the source
defined there, but the second residual differentiates the jump. -/
theorem rubi03_05Rule035LogOfFunctionOverQuadraticByParts_not_holds_complex :
    ¬ rubi03_05Rule035LogOfFunctionOverQuadraticByParts.HoldsForAllExponentsWithHeads rubi03_05Rule035LogOfFunctionOverQuadraticByParts.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := jumpIn B "u"
  have hE := jumpIn_admits hB "u"
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByParts.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi03_05Rule035LogOfFunctionOverQuadraticByParts.HoldsOnDomain _ _ _ _ rubi03_05Rule035LogOfFunctionOverQuadraticByParts.body at hD
  refine not_holdsOnDomain_of_shared_residual_undefined (r := rubi03_05Rule035LogOfFunctionOverQuadraticByParts) rfl ?_
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi03_05Rule035LogOfFunctionOverQuadraticByParts.integrals[1])
    (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByParts]) ?_ hD
  · intro i hi
    simp only [rubi03_05Rule035LogOfFunctionOverQuadraticByParts, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi03_05Rule035LogOfFunctionOverQuadraticByParts] at hc
    rcases hc with rfl | rfl <;> norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  · have hQ : ContinuousAt (fun v : ℂ => 1 + v + v ^ 2) 0 := by fun_prop
    filter_upwards [hQ.eventually_ne (show (1 : ℂ) + 0 + 0 ^ 2 ≠ 0 by norm_num)] with v hQv
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule035LogOfFunctionOverQuadraticByParts, E, jumpIn, FieldInterpretation.complex, PowerExtension.complexWithHeads,
        FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
        DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff, pointJump, hv, hQv, Complex.cpow_natCast]
  · intro Φ
    have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule035LogOfFunctionOverQuadraticByParts, E, jumpIn, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
      hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]


/-- At zero, `v(0) = 2` and `v(x) = 3` elsewhere, while `w = 2`. The first
residual differentiates `v` even though both logarithms have values. -/
theorem rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction_not_holds_real :
    ¬ rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := jumpIn B "v"
  have hE := jumpIn_admits hB "v"
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE)
  change rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℝ) ?_ ?_ (rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.integrals[0])
    (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction, E, jumpIn, FieldInterpretation.real, PowerExtension.realWithHeads,
        FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
        DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff, pointJump, hv]
  · have hdiff := pointJump_not_differentiable (show (2 : ℝ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction, E, jumpIn, FieldInterpretation.real, PowerExtension.realWithHeads,
      FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
      hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]


/-- At zero, `v(0) = 2` and `v(x) = 3` elsewhere, while `w = 2`. The first
residual differentiates `v` even though both logarithms have values. -/
theorem rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction_not_holds_complex :
    ¬ rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := jumpIn B "v"
  have hE := jumpIn_admits hB "v"
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.heads]) hE
  have hdom := rd.dom
  change ∀ f t, B.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt _ f.val t at hdom
  have hD := (h.2 E hE).2.2
  change rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.HoldsOnDomain _ _ _ _ rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction) rfl
    (fun _ => 1) (0 : ℂ) ?_ ?_ (rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.integrals[0])
    (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction]) ?_ hD
  · intro c hc
    simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction] at hc
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v = 0 <;>
      norm_num [rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction, E, jumpIn, FieldInterpretation.complex, PowerExtension.complexWithHeads,
        FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
        DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff, pointJump, hv]
  · have hdiff := pointJump_not_differentiable (show (2 : ℂ) ≠ 3 by norm_num)
    norm_num [rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction, E, jumpIn, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, FieldInterpretation.fnDefined, PrincipalDomain.complex, Complex.mem_slitPlane_iff,
      hdom, hdiff, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
      eval, evalArguments, evalBodies, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      assignmentWithIntegralValues]

end OSR.Rubi
