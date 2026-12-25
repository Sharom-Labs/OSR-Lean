module

public import OSR.HeadSemantics
import OSR.Toolkit.BranchCuts

@[expose] public section

/-!
# Rules with a branch cut where the integrand has other logarithms

`holdsForAllExponentsWithHeads_awayFromBranchCuts_result_recurrence` proves a rule in `offLog`, where every logarithm of the integrand must be off its cut.
Here only the listed expressions are: the other logarithms may be anywhere on their domain, as long as the proof
does not differentiate them.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A rule with residual integrals over ℂ, off the listed cuts. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_recurrence {hs : List HeadSemantics} {r : CalculusRule}
    (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ []) (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) r.body ∧
        ∀ e ∈ r.offCutComplex,
          DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) e ∧
          evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      (∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t,
        DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) i.2) ∧
      ∀ Φ : String → ℂ → ℂ,
        (∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
          (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result) ∧
            HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
              (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result)
              (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) r.body) t) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  obtain ⟨hs', hex, hne⟩ := hr
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · exact absurd hes hne
  rw [hes] at h1 h2
  refine ⟨h1, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hs']
  intro env hc t ht
  simp only [evalWithPowers_undefinedOnBranchCutsOf]
  exact h2 env hc t (ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex r.body (e :: es)).1 hv)

end OSR.Toolkit
