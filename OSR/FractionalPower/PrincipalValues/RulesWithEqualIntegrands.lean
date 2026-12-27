module

public import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Principal values for a rule that only rewrites its integrand

The result is the integral of a function that has a value and equals the integrand wherever the integrand has a value.  Then
nothing has to be differentiated, so constants on a cut need no attention.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- The rule says `∫ F = ∫ G`, without cuts and excluded points. -/
def _root_.OSR.Calculus.CalculusRule.onlyRewritesTo (r : CalculusRule) (G : Expr) : Prop :=
  r.shape = .antiderivRec ∧ r.integrals = [("I1", G)] ∧ r.result = .var "I1" ∧ r.x = "x" ∧ r.offCutComplex = [] ∧ r.excluded = []

theorem holdsOnDomain_of_same_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {r : CalculusRule} {G : Expr} {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop} (hr : r.onlyRewritesTo G)
    (hD : ∀ ρ n, D ρ (.var n))
    (h : ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C env c) → ∀ v, D (Function.update env r.x v) r.body →
      D (Function.update env r.x v) G ∧ evalWithPowers I P (Function.update env r.x v) r.body = evalWithPowers I P (Function.update env r.x v) G) :
    r.HoldsOnDomain I P D C r.body := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hr
  unfold CalculusRule.HoldsOnDomain
  simp only [h1, h2, h3, List.mem_singleton, forall_eq]
  intro env hc t ht
  refine ⟨ht.mono fun v hv => (h env hc v hv).1, fun Φ hΦ => ⟨.of_forall fun _ => hD _ _, ?_⟩⟩
  rw [(h env hc t ht.self_of_nhds).2]
  refine hΦ.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp [evalWithPowers, assignmentWithIntegralValues, h4]

/-- **A rule that rewrites its integrand to one with the same values.** -/
theorem holdsForAllExponentsWithHeads_of_same_integrand {r : CalculusRule} {hs : List HeadSemantics} {G : Expr} (hr : r.onlyRewritesTo G)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) → ∀ v,
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex r.varyingVariables
        (Function.update env r.x v) r.body →
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex r.varyingVariables
        (Function.update env r.x v) G ∧
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) r.body =
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) G) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨hsup, fun E hE => ⟨fun hne => absurd hr.2.2.2.2.1 hne, fun _ _ _ _ e he => by simp [hr.2.2.2.2.2] at he, ?_⟩⟩
  rw [hr.2.2.2.2.1, hr.2.2.2.2.2]
  exact holdsOnDomain_of_same_integrand hr (fun _ _ => by simp [HasValueOffCuts]) (h E hE)

/-- The same for a rule without heads. -/
theorem holdsForAllExponents_of_same_integrand {r : CalculusRule} {G : Expr} (hr : r.onlyRewritesTo G)
    (h : ∀ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex
        .complex env c) → ∀ v,
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex r.varyingVariables (Function.update env r.x v) r.body →
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex r.varyingVariables (Function.update env r.x v) G ∧
      evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env r.x v) r.body =
        evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env r.x v) G) :
    r.HoldsForAllExponents .complex :=
  holdsOnDomain_of_same_integrand hr (fun _ _ => by simp [HasValueOffCuts]) h

end OSR.FractionalPower
