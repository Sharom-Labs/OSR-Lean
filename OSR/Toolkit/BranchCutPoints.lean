module

public import OSR.Heads.PolyLog
public import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.ExcludedPoints

@[expose] public section

/-!
# Rules that leave out a branch cut and isolated points

`holdsForAllExponentsWithHeads_awayFromBranchCuts` for a rule that also has excluded points (`CalculusRule.excluded`), such as those where a
residual integrand divides by `a + b ln(c x^n)`.  Every logarithm and arctangent in the
excluded expressions has to be listed in `CalculusRule.offCutComplex` too.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {E : HeadInterpretation ℂ} {x : String} {cs : List Condition} {F G : Expr} {es ps : List Expr}
  {ints : List (String × Expr)}

/-- The excluded points are isolated off the cuts if they are in `complexAwayFromLogCut`. -/
theorem excludedPointsAreIsolatedForAllExponents_awayFromBranchCuts (hF : hasLogarithmFreeBinderBodies F = true) (hl : allLogarithmArgumentsAreListed es F = true)
    (hp : ∀ p ∈ ps, hasLogarithmFreeBinderBodies p = true) (hcs : ∀ c ∈ cs, isLogarithmFreeCondition c = true)
    (h : ExcludedPointsAreIsolatedForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) x cs F ps) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs (undefinedOnBranchCutsOf F es)
      ps := by
  intro env hc t ht p hm
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 hv
  refine (h env (fun c hm => conditionHoldsWithPowers_complexAwayFromLogCut (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (fun e he => (hv.2 e he).2) F).1 hF hl hv.1)
    p hm).mono fun v hv => ⟨(definedWithPowers_and_arguments_of_complexAwayFromLogCut p).1 (hp p hm) hv.1, ?_⟩
  have h2 := hv.2
  rwa [evalWithPowers_complexAwayFromLogCut p] at h2

/-- `reductionHoldsForAllExponents_awayFromBranchCuts` for a rule with excluded points. -/
theorem reductionHoldsForAllExponents_awayFromBranchCuts_excludedExpressionsNonzero (hF : hasLogarithmFreeBinderBodies F = true) (hG : hasLogarithmFreeBinderBodies G = true)
    (hi : ∀ i ∈ ints, hasLogarithmFreeBinderBodies i.2 = true) (hl : allLogarithmArgumentsAreListed es F = true)
    (hp : ∀ p ∈ ps, hasLogarithmFreeBinderBodies p = true) (hlp : ∀ p ∈ ps, allLogarithmArgumentsAreListed es p = true)
    (hcs : ∀ c ∈ cs, isLogarithmFreeCondition c = true)
    (h : ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) x cs (undefinedAtZerosOf F ps) G ints) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs
      (undefinedAtZerosOf (undefinedOnBranchCutsOf F es) ps) G ints := by
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hc t ht => ?_
  obtain ⟨h1, h2⟩ := reductionHoldsForAllExponents_excludedExpressionsNonzero.1 h env
    (fun c hm => conditionHoldsWithPowers_complexAwayFromLogCut (hcs c hm) (hc c hm)) t (ht.mono fun v hv => by
      have h3 := (definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 hv.1
      have h4 := fun e he => (h3.2 e he).2
      refine ⟨(definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed h4 F).1 hF hl h3.1, fun p hm =>
        ⟨(definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed h4 p).1 (hp p hm) (hlp p hm) (hv.2 p hm).1, ?_⟩⟩
      rw [evalWithPowers_complexAwayFromLogCut p]
      exact (hv.2 p hm).2)
  refine ⟨fun i him => (h1 i him).mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut i.2).1 (hi i him),
    fun Φ hΦ => ?_⟩
  obtain ⟨h3, h4⟩ := h2 Φ fun i him => by
    rw [evalWithPowers_complexAwayFromLogCut i.2]; exact hΦ i him
  refine ⟨h3.mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut G).1 hG, ?_⟩
  simp only [evalWithPowers_complexAwayFromLogCut] at h4
  simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h4

/-- The same for a rule whose residual integrals share a constant. -/
theorem sharedIntegralReductionHoldsForAllExponents_awayFromBranchCuts_excludedExpressionsNonzero (hF : hasLogarithmFreeBinderBodies F = true) (hG : hasLogarithmFreeBinderBodies G = true)
    (hi : ∀ i ∈ ints, hasLogarithmFreeBinderBodies i.2 = true) (hl : allLogarithmArgumentsAreListed es F = true)
    (hp : ∀ p ∈ ps, hasLogarithmFreeBinderBodies p = true) (hlp : ∀ p ∈ ps, allLogarithmArgumentsAreListed es p = true)
    (hcs : ∀ c ∈ cs, isLogarithmFreeCondition c = true)
    (h : SharedIntegralReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) x cs (undefinedAtZerosOf F ps) G ints) :
    SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs
      (undefinedAtZerosOf (undefinedOnBranchCutsOf F es) ps) G ints := by
  refine sharedIntegralReductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hc t ht Φ hΦ => ?_
  obtain ⟨h1, h3, h4⟩ := sharedIntegralReductionHoldsForAllExponents_excludedExpressionsNonzero.1 h env
    (fun c hm => conditionHoldsWithPowers_complexAwayFromLogCut (hcs c hm) (hc c hm)) t (ht.mono fun v hv => by
      have h3 := (definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 hv.1
      have h4 := fun e he => (h3.2 e he).2
      refine ⟨(definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed h4 F).1 hF hl h3.1, fun p hm =>
        ⟨(definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed h4 p).1 (hp p hm) (hlp p hm) (hv.2 p hm).1, ?_⟩⟩
      rw [evalWithPowers_complexAwayFromLogCut p]
      exact (hv.2 p hm).2) Φ fun i him => by rw [evalWithPowers_complexAwayFromLogCut i.2]; exact hΦ i him
  refine ⟨fun i him => (h1 i him).mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut i.2).1 (hi i him),
    h3.mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut G).1 hG, ?_⟩
  simp only [evalWithPowers_complexAwayFromLogCut] at h4
  simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h4

/-- What `holdsForAllExponentsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero` asks of a rule besides its proof; `by decide` shows it. -/
def satisfiesOffCutRequirementsWithExcludedPoints (r : CalculusRule) : Bool :=
  decide (r.shape = .antiderivRec ∨ r.shape = .antiderivShared) && !r.excluded.isEmpty &&
    !r.offCutComplex.isEmpty && hasLogarithmFreeBinderBodies r.body && hasLogarithmFreeBinderBodies r.result &&
    r.integrals.all (hasLogarithmFreeBinderBodies ·.2) && allLogarithmArgumentsAreListed r.offCutComplex r.body &&
    r.excluded.all hasLogarithmFreeBinderBodies && r.excluded.all (allLogarithmArgumentsAreListed r.offCutComplex) && r.conditions.all isLogarithmFreeCondition

/-- **A rule off its branch cuts and its excluded points over ℂ**, from a proof in `complexAwayFromLogCut`. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero {hs : List HeadSemantics} {r : CalculusRule} (hr : satisfiesOffCutRequirementsWithExcludedPoints r = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
      r.HoldsAwayFromExcludedPointsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E)) : r.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  simp only [satisfiesOffCutRequirementsWithExcludedPoints, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hex⟩, hne⟩, hF⟩, hG⟩, hi⟩, hl⟩, hp⟩, hlp⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  rcases hps : r.excluded with _ | ⟨p, ps⟩
  · simp [hps] at hex
  rw [hes] at h1 hl hlp
  rw [hps] at hp hlp
  refine ⟨h1, ?_⟩
  rcases hs with hs | hs <;>
    simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hps, CalculusRule.HoldsForIntegrandWithPowers, hs] at h2 ⊢
  · exact ⟨excludedPointsAreIsolatedForAllExponents_awayFromBranchCuts hF hl hp hcs h2.1,
      reductionHoldsForAllExponents_awayFromBranchCuts_excludedExpressionsNonzero hF hG hi hl hp hlp hcs h2.2⟩
  · exact ⟨excludedPointsAreIsolatedForAllExponents_awayFromBranchCuts hF hl hp hcs h2.1,
      sharedIntegralReductionHoldsForAllExponents_awayFromBranchCuts_excludedExpressionsNonzero hF hG hi hl hp hlp hcs h2.2⟩

/-- Where `PolyLog[2, z]` is off its cut, `ln(1 - z)` is. -/
theorem one_sub_mem_slitPlane_of_mem_polyLogPlane {z : ℂ} (hz : z ∈ Heads.polyLogPlane) : 1 - z ∈ Complex.slitPlane := by
  rcases hz with h | h
  · exact Complex.mem_slitPlane_iff.2 (.inr (by simpa using h))
  · exact Complex.mem_slitPlane_iff.2 (.inl (by simpa using h))

/-- `f (d + e x)^n` varies, for a cut in the argument of its logarithm. -/
theorem branchCutsAreThin_mul_linear_pow {f d e n : String} (hfx : f ≠ x) (hdx : d ≠ x) (hex : e ≠ x)
    (hnx : n ≠ x) (hf : .ne (.var f) (.int 0) ∈ cs) (he : .ne (.var e) (.int 0) ∈ cs)
    (hn : .ne (.var n) (.int 0) ∈ cs)
    (hw : containsSubterm (.app2 .mul (.var f) (.pow (.app2 .add (.var d) (.app2 .mul (.var e) (.var x)))
      (.var n))) F = true)
    (hw' : containsSubterm (.pow (.app2 .add (.var d) (.app2 .mul (.var e) (.var x))) (.var n)) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F
      [.app2 .mul (.var f) (.pow (.app2 .add (.var d) (.app2 .mul (.var e) (.var x))) (.var n))] :=
  branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (by simpa using hw) fun env hcs t hF a ha => by
    obtain rfl := List.mem_singleton.1 ha
    have h1 := hcs _ hf
    have h2 := hcs _ he
    have h3 := hcs _ hn
    simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Int.cast_zero, true_and] at h1 h2 h3
    have h4 := pow_defined_of_definedWithPowers _ hnx (hF _ hw')
    simp only [evalWithPowers, Function.update_self, Function.update_of_ne hdx, Function.update_of_ne hex] at h4
    refine ((((HasNonzeroDerivativeNear.var t).const_mul h2).const_add (env d)).pow h3 h4 |>.const_mul h1).congr
      fun v => ?_
    simp [evalWithPowers, PowerExtension.complexWithHeads, Function.update_of_ne hdx, Function.update_of_ne hex,
      Function.update_of_ne hfx, Function.update_of_ne hnx]

end OSR.Toolkit
