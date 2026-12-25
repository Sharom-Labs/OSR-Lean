module

public import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules051To072AndUnreleasedRules071To072
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-! # Rubi section 7.3.7: why conditions are necessary

A rule for an arbitrary function `u` asks that a function of `u` is differentiable (`osr1#differentiable`).
Here the converse is proved: if the rule without that condition holds, then the condition holds for every
`u` for which that function has a value on some open set.  The laws assumed hold over ℝ and ℂ, where the
rule is proved.  No other module imports this one; `data/rule-notes.tsv` names the theorems. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OSR.Rubi

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The condition of `rule67_differentiable` is exact: if `rubi07_03_07Rule067ArctanhOfFunctionReduction` holds for `u`, so does the condition. -/
theorem rubi07_03_07Rule067ArctanhOfFunctionReduction_differentiable_condition_necessary (ic : InverseFunctionDerivativeLaws I) (K : PowerDerivativeLaws I P)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule067ArctanhOfFunctionReduction.conditions rubi07_03_07Rule067ArctanhOfFunctionReduction.body rubi07_03_07Rule067ArctanhOfFunctionReduction.result rubi07_03_07Rule067ArctanhOfFunctionReduction.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arctanh (.fn "u" (.args [(.var "x")])))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctanh (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rubi07_03_07Rule067ArctanhOfFunctionReduction]) t (hN.mono fun v hv => by
    simp [rubi07_03_07Rule067ArctanhOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rubi07_03_07Rule067ArctanhOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArguments, Defined, DefinedArguments] at hv ⊢
  exact (ic.arctanh _ hv.2).differentiableAt.comp t h1.1.2.2.self_of_nhds

/-- The condition of `rubi07_03_07Rule068ArccothOfFunctionReductionDifferentiableFunction` is exact: if `rubi07_03_07Rule068ArccothOfFunctionReduction` holds for `u`, so does the condition. -/
theorem rubi07_03_07Rule068ArccothOfFunctionReduction_differentiable_condition_necessary (ic : InverseFunctionDerivativeLaws I) (K : PowerDerivativeLaws I P)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule068ArccothOfFunctionReduction.conditions rubi07_03_07Rule068ArccothOfFunctionReduction.body rubi07_03_07Rule068ArccothOfFunctionReduction.result rubi07_03_07Rule068ArccothOfFunctionReduction.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))]) (.args [])) := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2
    ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rubi07_03_07Rule068ArccothOfFunctionReduction]) t (hN.mono fun v hv => by
    simp [rubi07_03_07Rule068ArccothOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
      K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
    exact ⟨⟨hv.1.1, .inl hv.1.2⟩, hv.2⟩)).1
  simp [rubi07_03_07Rule068ArccothOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArguments, Defined, DefinedArguments, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
  exact (ic.arctanh _ hv.2).differentiableAt.comp t (h1.1.2.2.self_of_nhds.fun_inv hv.1.2)

end OSR.Rubi
