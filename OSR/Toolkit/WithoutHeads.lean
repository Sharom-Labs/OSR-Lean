module

public import OSR.Toolkit.HeadFree

@[expose] public section

/-!
# Rules without heads, over ℝ and ℂ, with an open part

`OSR.Toolkit.HeadFree` passes from `FieldInterpretation.real` to `FieldInterpretation.real.withExt E` for an expression.
Here the same is done for a whole reduction rule, over ℝ and over ℂ.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

section

variable {α : Type} [Field α] {I : FieldInterpretation α}

/-- The same power extension, for an interpretation with an open part. -/
def PowerExtension.withHeadInterpretation (P : PowerExtension I) (E : HeadInterpretation α) : PowerExtension (I.withHeadInterpretation E) where
  pow := P.pow
  powDefined := P.powDefined

variable (P : PowerExtension I) (E : HeadInterpretation α)

theorem evalWithPowers_and_definedWithPowers_withHeadInterpretation (A : String → α) : ∀ {e : Expr}, headFree e = true →
    evalWithPowers (I.withHeadInterpretation E) (P.withHeadInterpretation E) A e = evalWithPowers I P A e ∧
      (DefinedWithPowers (I.withHeadInterpretation E) (P.withHeadInterpretation E) A e ↔ DefinedWithPowers I P A e)
  | .var _, _ | .int _, _ | .const .pi, _ => ⟨rfl, Iff.rfl⟩
  | .app1 o a, h => by
    obtain ⟨h₁, h₂⟩ := evalWithPowers_and_definedWithPowers_withHeadInterpretation A (e := a) h
    cases o <;> refine ⟨?_, ?_⟩ <;> simp only [evalWithPowers, DefinedWithPowers, h₁, h₂] <;> try rfl
  | .app2 o a b, h => by
    simp only [headFree, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := evalWithPowers_and_definedWithPowers_withHeadInterpretation A h.1
    obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_withHeadInterpretation A h.2
    cases o <;> refine ⟨?_, ?_⟩ <;> simp only [evalWithPowers, DefinedWithPowers, h₁, h₂, h₃, h₄] <;> try rfl
  | .pow a b, h => by
    simp only [headFree, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := evalWithPowers_and_definedWithPowers_withHeadInterpretation A h.1
    obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_withHeadInterpretation A h.2
    refine ⟨?_, ?_⟩ <;> simp only [evalWithPowers, DefinedWithPowers, h₁, h₂, h₃, h₄] <;> try rfl

theorem conditionHoldsWithPowers_withHeadInterpretation_iff (A : String → α) : ∀ {c : Condition}, conditionIsHeadFree c = true →
    (ConditionHoldsWithPowers (I.withHeadInterpretation E) (P.withHeadInterpretation E) A c ↔ ConditionHoldsWithPowers I P A c)
  | .or c d, h => by
    simp only [conditionIsHeadFree, Bool.and_eq_true] at h
    exact or_congr (conditionHoldsWithPowers_withHeadInterpretation_iff A h.1) (conditionHoldsWithPowers_withHeadInterpretation_iff A h.2)
  | .ne a b, h | .gt a b, h | .eq a b, h | .ge a b, h => by
    simp only [conditionIsHeadFree, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := evalWithPowers_and_definedWithPowers_withHeadInterpretation P E A h.1
    obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_withHeadInterpretation P E A h.2
    simp only [ConditionHoldsWithPowers, h₁, h₂, h₃, h₄] <;> rfl
  | .int a, h | .nint a, h | .rat a, h | .nrat a, h | .defined a, h => by
    obtain ⟨h₁, h₂⟩ := evalWithPowers_and_definedWithPowers_withHeadInterpretation P E A (e := a) h
    simp only [ConditionHoldsWithPowers, h₁, h₂] <;> rfl

end

/-- The rule is a reduction without heads, functions, excluded points, and branch cuts. -/
def isReductionWithoutHeads (r : CalculusRule) : Bool :=
  decide (r.shape = .antiderivRec) && headFree r.body && headFree r.result &&
    r.integrals.all (headFree ·.2) && r.conditions.all conditionIsHeadFree && r.excluded.isEmpty &&
    r.offCutReal.isEmpty && r.offCutComplex.isEmpty

theorem reductionHoldsForAllExponents_withHeadInterpretation {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} {x : String} {cs : List Condition} {F G : Expr} {ints : List (String × Expr)}
    (E : HeadInterpretation 𝕜) (hF : headFree F = true) (hG : headFree G = true)
    (hi : ints.all (headFree ·.2) = true) (hc : cs.all conditionIsHeadFree = true)
    (h : ReductionHoldsForAllExponents I P x cs F G ints) :
    ReductionHoldsForAllExponents (I.withHeadInterpretation E) (P.withHeadInterpretation E) x cs F G ints := by
  rw [List.all_eq_true] at hi hc
  intro env hcs t ht
  obtain ⟨h₁, h₂⟩ := h env (fun c hm => (conditionHoldsWithPowers_withHeadInterpretation_iff P E _ (hc c hm)).1 (hcs c hm)) t
    (ht.mono fun v => (evalWithPowers_and_definedWithPowers_withHeadInterpretation P E _ hF).2.1)
  refine ⟨fun i hm => (h₁ i hm).mono fun v => (evalWithPowers_and_definedWithPowers_withHeadInterpretation P E _ (hi i hm)).2.2, fun
      Φ hΦ => ?_⟩
  obtain ⟨h₃, h₄⟩ := h₂ Φ fun i hm => by
    have := hΦ i hm
    rwa [(evalWithPowers_and_definedWithPowers_withHeadInterpretation P E _ (hi i hm)).1] at this
  simp only [(evalWithPowers_and_definedWithPowers_withHeadInterpretation P E _ hF).1, (evalWithPowers_and_definedWithPowers_withHeadInterpretation P E _ hG).1]
  exact ⟨h₃.mono fun v => (evalWithPowers_and_definedWithPowers_withHeadInterpretation P E _ hG).2.2, h₄⟩

/-- `CalculusRule.HoldsForAllExponents` over ℝ gives the core v2 statement, for a reduction without heads. -/
theorem holdsForAllExponentsWithHeads_real_of_holds_f {r : CalculusRule} (hr : isReductionWithoutHeads r = true)
    (h : r.HoldsForAllExponents .real) :
    r.HoldsForAllExponentsWithHeads [] .real := by
  simp only [isReductionWithoutHeads, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hF⟩, hG⟩, hi⟩, hc⟩, hx⟩, hR⟩, -⟩ := hr
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsForAllExponents, hs] at h
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, hR, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hx, CalculusRule.HoldsForIntegrandWithPowers, hs]
  exact reductionHoldsForAllExponents_withHeadInterpretation E hF hG hi hc h

/-- `CalculusRule.HoldsForAllExponents` over ℂ gives the core v2 statement, for a reduction without heads. -/
theorem holdsForAllExponentsWithHeads_complex_of_holds_f {r : CalculusRule} (hr : isReductionWithoutHeads r = true)
    (h : r.HoldsForAllExponents .complex) : r.HoldsForAllExponentsWithHeads [] .complex := by
  simp only [isReductionWithoutHeads, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hF⟩, hG⟩, hi⟩, hc⟩, hx⟩, -⟩, hC⟩ := hr
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsForAllExponents, hs] at h
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, hC, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hx, CalculusRule.HoldsForIntegrandWithPowers, hs]
  exact reductionHoldsForAllExponents_withHeadInterpretation E hF hG hi hc h

end OSR.FractionalPower
