module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules038To041
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-! # Rubi section 5.1.6: why conditions are necessary

A rule for an arbitrary function `u` asks that a function of `u` is differentiable (`osr1#differentiable`).
Here the converse is proved: if the rule without that condition holds, then the condition holds for every
`u` for which that function has a value on some open set.  The laws assumed hold over ℂ, where the
rule is proved.  No other module imports this one; `data/rule-notes.tsv` names the theorems. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OSR.Rubi

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The condition of `rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction` is exact: if `rubi05_01_06Rule038ArcsinOfFunctionReduction` holds for `u`, so does the condition. -/
theorem rubi05_01_06Rule038ArcsinOfFunctionReduction_differentiable_condition_necessary (ic : InverseFunctionDerivativeLaws I) (K : PowerDerivativeLaws I P)
    (he : ∀ u, I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule038ArcsinOfFunctionReduction.conditions rubi05_01_06Rule038ArcsinOfFunctionReduction.body rubi05_01_06Rule038ArcsinOfFunctionReduction.result rubi05_01_06Rule038ArcsinOfFunctionReduction.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arcsin (.fn "u" (.args [(.var "x")])))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsin (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rubi05_01_06Rule038ArcsinOfFunctionReduction]) t (hN.mono fun v hv => by
    simp [rubi05_01_06Rule038ArcsinOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rubi05_01_06Rule038ArcsinOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArguments, Defined, DefinedArguments] at hv ⊢
  exact (ic.arcsin _ hv.2 (he _ hv.2)).differentiableAt.comp t h1.1.2.2.self_of_nhds

/-- The condition of `rule39_differentiable` is exact: if `rubi05_01_06Rule039ArccosOfFunctionReduction` holds for `u`, so does the condition. -/
theorem rubi05_01_06Rule039ArccosOfFunctionReduction_differentiable_condition_necessary (ic : InverseFunctionDerivativeLaws I) (K : PowerDerivativeLaws I P)
    (he : ∀ u, I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule039ArccosOfFunctionReduction.conditions rubi05_01_06Rule039ArccosOfFunctionReduction.body rubi05_01_06Rule039ArccosOfFunctionReduction.result rubi05_01_06Rule039ArccosOfFunctionReduction.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arccos (.fn "u" (.args [(.var "x")])))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccos (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rubi05_01_06Rule039ArccosOfFunctionReduction]) t (hN.mono fun v hv => by
    simp [rubi05_01_06Rule039ArccosOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rubi05_01_06Rule039ArccosOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArguments, Defined, DefinedArguments] at hv ⊢
  exact (ic.arccos _ ((ic.arccos_iff _).1 hv.2) (he _ hv.2)).differentiableAt.comp t h1.1.2.2.self_of_nhds

end OSR.Rubi
