module

public import OSR.Toolkit.BranchCutLogarithm

@[expose] public section

/-!
# Rules that leave out a branch cut of the result only

`holdsForAllExponentsWithHeads_awayFromBranchCuts` gives the proof in `offLog` only that the integrand is defined, so the listed cuts have to
follow from it. Here the proof may also use that every listed expression is off its cut, which a result
with a logarithm that the integrand does not have needs.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `holdsForAllExponentsWithHeads_awayFromBranchCuts` for a rule without residual integrals whose result has further branch cuts. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_result {hs : List HeadSemantics} {r : CalculusRule}
    (hr : (decide (r.shape = .antideriv) && satisfiesOffCutRequirements r) = true) (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) r.body) →
      (∀ᶠ v in 𝓝 t, ∀ e ∈ r.offCutComplex,
        evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) r.result) ∧
        HasDerivAt (fun v => evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) r.result)
          (evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x t) r.body) t) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  simp only [satisfiesOffCutRequirements, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', List.all_eq_true] at hr
  obtain ⟨hs, ⟨⟨⟨⟨⟨⟨-, hex⟩, hne⟩, hF⟩, hG⟩, -⟩, hl⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  rw [hes] at h1 h2 hl
  refine ⟨h1, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hs]
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex r.body (e :: es)).1 hv
  obtain ⟨h3, h4⟩ := h2 env (fun c hm => conditionHoldsWithPowers_complexAwayFromLogCut (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (fun e he => (hv.2 e he).2) _).1 hF hl hv.1)
    (ht'.mono fun v hv e he => by rw [evalWithPowers_complexAwayFromLogCut]; exact (hv.2 e he).2)
  refine ⟨h3.mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut _).1 hG, ?_⟩
  simp only [evalWithPowers_complexAwayFromLogCut] at h4
  simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h4

/-- `holdsForAllExponentsWithHeads_awayFromBranchCuts_result` for a rule with residual integrals. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_result_recurrence {hs : List HeadSemantics} {r : CalculusRule}
    (hr : (decide (r.shape = .antiderivRec) && satisfiesOffCutRequirements r) = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) r.body) →
      (∀ᶠ v in 𝓝 t, ∀ e ∈ r.offCutComplex,
        evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      (∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t,
        DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) i.2) ∧
      ∀ Φ : String → ℂ → ℂ,
        (∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
          (evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E)
            (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result) ∧
            HasDerivAt (fun v => evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E)
              (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result)
              (evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x t) r.body) t) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  simp only [satisfiesOffCutRequirements, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', List.all_eq_true] at hr
  obtain ⟨hs, ⟨⟨⟨⟨⟨⟨-, hex⟩, hne⟩, hF⟩, hG⟩, hi⟩, hl⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  rw [hes] at h1 h2 hl
  refine ⟨h1, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hs]
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex r.body (e :: es)).1 hv
  obtain ⟨h3, h4⟩ := h2 env (fun c hm => conditionHoldsWithPowers_complexAwayFromLogCut (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (fun e he => (hv.2 e he).2) _).1 hF hl hv.1)
    (ht'.mono fun v hv e he => by rw [evalWithPowers_complexAwayFromLogCut]; exact (hv.2 e he).2)
  refine ⟨fun i him => (h3 i him).mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut i.2).1 (hi i him),
    fun Φ hΦ => ?_⟩
  obtain ⟨h5, h6⟩ := h4 Φ fun i him => by rw [evalWithPowers_complexAwayFromLogCut i.2]; exact hΦ i him
  refine ⟨h5.mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut _).1 hG, ?_⟩
  simp only [evalWithPowers_complexAwayFromLogCut] at h6
  simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h6

end OSR.Toolkit
