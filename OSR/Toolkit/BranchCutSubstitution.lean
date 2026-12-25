module

public import OSR.Toolkit.BranchCutLogarithm
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Substitution rules off their branch cuts

`holdsForAllExponentsWithHeads_awayFromBranchCuts` for the shape `antiderivSubst`, whose result has antiderivatives at the values of
other expressions.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {E : HeadInterpretation ℂ}

theorem substitutedValueAtWithPowers_complexAwayFromLogCut (env : String → ℂ) (subs : List (String × Expr)) (x h : String) (v : ℂ) :
    substitutedValueAtWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env subs x h v =
      substitutedValueAtWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env subs x h v := by
  simp only [substitutedValueAtWithPowers, evalWithPowers_complexAwayFromLogCut]

theorem assignmentWithSubstitutedIntegralValuesWithPowers_complexAwayFromLogCut (env : String → ℂ) (holes : List String) (subs : List (String × Expr))
    (Φ : String → ℂ → ℂ) (x : String) (v : ℂ) :
    assignmentWithSubstitutedIntegralValuesWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env holes subs Φ x v =
      assignmentWithSubstitutedIntegralValuesWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env holes subs Φ x v := by
  simp only [assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers_complexAwayFromLogCut]

variable {x : String} {cs : List Condition} {F G : Expr} {es : List Expr}
  {ints subs : List (String × Expr)}

/-- `reductionHoldsForAllExponents_awayFromBranchCuts` for a rule with substitutions. -/
theorem substitutionHoldsForAllExponents_awayFromBranchCuts (hF : hasLogarithmFreeBinderBodies F = true) (hG : hasLogarithmFreeBinderBodies G = true)
    (hi : ∀ i ∈ ints, hasLogarithmFreeBinderBodies i.2 = true)
    (hs : ∀ i ∈ ints, ∀ g, subs.lookup i.1 = some g → hasLogarithmFreeBinderBodies g = true)
    (hl : allLogarithmArgumentsAreListed es F = true) (hcs : ∀ c ∈ cs, isLogarithmFreeCondition c = true)
    (h : SubstitutionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) x cs F G ints subs) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs
      (undefinedOnBranchCutsOf F es) G ints subs := by
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 hv
  obtain ⟨h1, h2⟩ := h env (fun c hm => conditionHoldsWithPowers_complexAwayFromLogCut (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (fun e he => (hv.2 e he).2) F).1 hF hl hv.1)
  simp only [substitutedValueAtWithPowers_complexAwayFromLogCut, assignmentWithSubstitutedIntegralValuesWithPowers_complexAwayFromLogCut, evalWithPowers_complexAwayFromLogCut] at h1 h2
  refine ⟨fun i him => ⟨(h1 i him).1.mono fun v hv g hg =>
      (definedWithPowers_and_arguments_of_complexAwayFromLogCut g).1 (hs i him g hg) (hv g hg),
    (h1 i him).2.mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut i.2).1 (hi i him)⟩, fun Φ hΦ => ?_⟩
  obtain ⟨h3, h4⟩ := h2 Φ hΦ
  refine ⟨h3.mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut G).1 hG, ?_⟩
  simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h4

/-- What `holdsForAllExponentsWithHeads_awayFromBranchCuts_substitution` asks of a rule besides its proof; `by decide` shows it. -/
def satisfiesOffCutSubstitutionRequirements (r : CalculusRule) : Bool :=
  decide (r.shape = .antiderivSubst) && r.excluded.isEmpty && !r.offCutComplex.isEmpty &&
    hasLogarithmFreeBinderBodies r.body && hasLogarithmFreeBinderBodies r.result && r.integrals.all (hasLogarithmFreeBinderBodies ·.2) &&
    r.integrals.all (fun i => (r.substs.lookup i.1).all hasLogarithmFreeBinderBodies) &&
    allLogarithmArgumentsAreListed r.offCutComplex r.body && r.conditions.all isLogarithmFreeCondition

/-- **A substitution rule off its branch cuts over ℂ**, from a proof in `complexAwayFromLogCut`. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_substitution {hs : List HeadSemantics} {r : CalculusRule} (hr : satisfiesOffCutSubstitutionRequirements r = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
      r.HoldsAwayFromExcludedPointsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E)) : r.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  simp only [satisfiesOffCutSubstitutionRequirements, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', List.all_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hshape, hex⟩, hne⟩, hF⟩, hG⟩, hi⟩, hg⟩, hl⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  · rw [hes] at h1 hl
    refine ⟨h1, ?_⟩
    simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hshape] at h2 ⊢
    exact substitutionHoldsForAllExponents_awayFromBranchCuts hF hG hi
      (fun i him g hig => by simpa [hig] using hg i him) hl hcs h2

end OSR.Toolkit
