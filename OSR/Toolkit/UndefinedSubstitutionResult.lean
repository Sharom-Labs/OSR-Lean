module

public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A literal divisor in a substitution's result can fail even if the coordinate and residual
have values. Affine residual primitives give the required derivatives at the substituted point. -/
theorem not_holdsOnDomain_of_substitution_result_undefined
    {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {r : CalculusRule} {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}
    (hshape : r.shape = .antiderivSubst) (hlookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ r.conditions, C env c)
    (hF : ∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.body)
    (hG : ∀ Φ, ¬ D (assignmentWithSubstitutedIntegralValuesWithPowers I P env
      (r.integrals.map Prod.fst) r.substs Φ r.x t) r.result) :
    ¬ r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hshape]
  intro h
  let s n := substitutedValueAtWithPowers I P env r.substs r.x n t
  let slope n := evalWithPowers I P (Function.update env r.x (s n)) ((r.integrals.lookup n).getD r.body)
  apply hG (fun n v => v * slope n)
  refine ((h env hc t hF).2 _ fun i hi => ?_).1.self_of_nhds
  simpa [slope, hlookup i hi, s] using (hasDerivAt_id' (s i.1)).mul_const (slope i.1)

end OSR.Toolkit
