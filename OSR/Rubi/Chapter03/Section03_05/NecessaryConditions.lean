module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-! # Rubi section 3.5: why conditions are necessary

A rule for an arbitrary function `u` asks that a function of `u` is differentiable (`osr1#differentiable`).
Here the converse is proved: if the rule without that condition holds, then the condition holds for every
`u` for which that function has a value on some open set.  The laws assumed hold over ℝ, where the
rule is proved.  No other module imports this one; `data/rule-notes.tsv` names the theorems. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OSR.Rubi

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The condition of `rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction` is exact: if `rubi03_05Rule031LogOfFunctionReduction` holds for `u`, so does the condition. -/
theorem rubi03_05Rule031LogOfFunctionReduction_differentiable_condition_necessary (lc : LogDerivativeLaws I) (K : PowerDerivativeLaws I P)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : ReductionHoldsForAllExponents I P "x" rubi03_05Rule031LogOfFunctionReduction.conditions rubi03_05Rule031LogOfFunctionReduction.body rubi03_05Rule031LogOfFunctionReduction.result rubi03_05Rule031LogOfFunctionReduction.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rubi03_05Rule031LogOfFunctionReduction]) t (hN.mono fun v hv => by
    simp [rubi03_05Rule031LogOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rubi03_05Rule031LogOfFunctionReduction, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArguments, Defined, DefinedArguments] at hv ⊢
  exact (lc.ln _ hv.2).differentiableAt.comp t h1.1.2.2.self_of_nhds

end OSR.Rubi
