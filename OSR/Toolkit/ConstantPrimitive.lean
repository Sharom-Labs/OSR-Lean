module

public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Integrate a source that is constant under changes to the bound variable.
The result keeps the source's definedness via `hG`, in the chosen domain. -/
theorem holds_constant_body_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}
    {r : CalculusRule} (hr : r.shape = .antideriv)
    (hG : ∀ env t, D (Function.update env r.x t) r.body →
      D (Function.update env r.x t) r.result)
    (he : ∀ env, (∀ c ∈ r.conditions, C env c) → ∀ v t,
      evalWithPowers I P (Function.update env r.x v) r.body =
        evalWithPowers I P (Function.update env r.x t) r.body)
    (hR : ∀ env v, evalWithPowers I P (Function.update env r.x v) r.result =
      v * evalWithPowers I P (Function.update env r.x v) r.body) :
    r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hr]
  intro env hc t hD
  refine ⟨hD.mono (hG env), ?_⟩
  have h : HasDerivAt (fun v : 𝕜 => v * evalWithPowers I P (Function.update env r.x t) r.body)
      (evalWithPowers I P (Function.update env r.x t) r.body) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const
      (evalWithPowers I P (Function.update env r.x t) r.body)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  exact (hR env v).trans (congrArg (v * ·) (he env hc v t))

end OSR.Toolkit
