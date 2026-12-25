module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules017To018
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-! # Rubi section 7.1.6: why conditions are necessary

A rule for an arbitrary function `u` asks that a function of `u` is differentiable (`osr1#differentiable`).
Here the converse is proved: if the rule without that condition holds, then the condition holds for every
`u` for which that function has a value on some open set.  The laws assumed hold over ℝ and ℂ, where the
rule is proved.  No other module imports this one; `data/rule-notes.tsv` names the theorems. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OSR.Rubi

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The condition of `rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction` is exact: if `rubi07_01_06Rule017ArcsinhOfFunctionReduction` holds for `u`, so does the condition. -/
theorem rubi07_01_06Rule017ArcsinhOfFunctionReduction_differentiable_condition_necessary (ic : InverseFunctionDerivativeLaws I) (K : PowerDerivativeLaws I P)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule017ArcsinhOfFunctionReduction.conditions rubi07_01_06Rule017ArcsinhOfFunctionReduction.body rubi07_01_06Rule017ArcsinhOfFunctionReduction.result rubi07_01_06Rule017ArcsinhOfFunctionReduction.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arcsinh (.fn "u" (.args [(.var "x")])))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsinh (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rubi07_01_06Rule017ArcsinhOfFunctionReduction]) t (hN.mono fun v hv => by
    simp [rubi07_01_06Rule017ArcsinhOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rubi07_01_06Rule017ArcsinhOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArguments, Defined, DefinedArguments] at hv ⊢
  exact (ic.arcsinh _ hv.2).differentiableAt.comp t h1.1.2.2.self_of_nhds

end OSR.Rubi
