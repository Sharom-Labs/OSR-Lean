module

public import OSR.HeadSemantics
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Rules without heads, over ℝ with an open part

`CalculusRule.HoldsForAllExponentsWithHeads` reads a rule in `FieldInterpretation.real.withExt E` for every `E`. If no part of the rule
contains a head or a function metavariable, that is the same as reading it in `FieldInterpretation.real`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `e` contains no head, no function metavariable, and no binder. -/
def headFree : Expr → Bool
  | .var _ | .int _ | .const _ => true
  | .app1 _ a => headFree a
  | .app2 _ a b => headFree a && headFree b
  | .pow a b => headFree a && headFree b
  | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => false

/-- `headFree` for a condition. -/
def conditionIsHeadFree : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => headFree a && headFree b
  | .int a | .nint a | .rat a | .nrat a | .defined a => headFree a
  | .or c d => conditionIsHeadFree c && conditionIsHeadFree d
  | .pred _ _ _ _ => false

variable (E : HeadInterpretation ℝ)

theorem evalWithPowers_withHeadInterpretation (A : String → ℝ) : ∀ {e : Expr}, headFree e = true →
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A e = evalWithPowers FieldInterpretation.real PowerExtension.real A e
  | .var _, _ | .int _, _ | .const .pi, _ => rfl
  | .app1 o a, h => by
    have := evalWithPowers_withHeadInterpretation A (e := a) h
    cases o <;> simp only [evalWithPowers, this] <;> rfl
  | .app2 o a b, h => by
    simp only [headFree, Bool.and_eq_true] at h
    have h₁ := evalWithPowers_withHeadInterpretation A h.1
    have h₂ := evalWithPowers_withHeadInterpretation A h.2
    cases o <;> simp only [evalWithPowers, h₁, h₂] <;> rfl
  | .pow a b, h => by
    simp only [headFree, Bool.and_eq_true] at h
    have h₁ := evalWithPowers_withHeadInterpretation A h.1
    have h₂ := evalWithPowers_withHeadInterpretation A h.2
    simp only [evalWithPowers, h₁, h₂]
    rfl

theorem definedWithPowers_withHeadInterpretation (A : String → ℝ) : ∀ {e : Expr}, headFree e = true →
    (DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A e ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A e)
  | .var _, _ | .int _, _ | .const _, _ => Iff.rfl
  | .app1 o a, h => by
    have h₁ := definedWithPowers_withHeadInterpretation A (e := a) h
    have h₂ := evalWithPowers_withHeadInterpretation E A (e := a) h
    cases o <;> simp only [DefinedWithPowers, h₁, h₂] <;> rfl
  | .app2 o a b, h => by
    simp only [headFree, Bool.and_eq_true] at h
    have h₁ := definedWithPowers_withHeadInterpretation A h.1
    have h₂ := definedWithPowers_withHeadInterpretation A h.2
    have h₃ := evalWithPowers_withHeadInterpretation E A h.1
    have h₄ := evalWithPowers_withHeadInterpretation E A h.2
    cases o <;> simp only [DefinedWithPowers, h₁, h₂, h₃, h₄] <;> rfl
  | .pow a b, h => by
    simp only [headFree, Bool.and_eq_true] at h
    have h₁ := definedWithPowers_withHeadInterpretation A h.1
    have h₂ := definedWithPowers_withHeadInterpretation A h.2
    have h₃ := evalWithPowers_withHeadInterpretation E A h.1
    have h₄ := evalWithPowers_withHeadInterpretation E A h.2
    simp only [DefinedWithPowers, h₁, h₂, h₃, h₄]
    rfl

theorem conditionHoldsWithPowers_withHeadInterpretation (A : String → ℝ) : ∀ {c : Condition}, conditionIsHeadFree c = true →
    ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A c → ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real A c
  | .or c d, h, h' => by
    simp only [conditionIsHeadFree, Bool.and_eq_true] at h
    exact h'.imp (conditionHoldsWithPowers_withHeadInterpretation A h.1) (conditionHoldsWithPowers_withHeadInterpretation A h.2)
  | .ne a b, h, h' | .gt a b, h, h' | .eq a b, h, h' | .ge a b, h, h' => by
    simp only [conditionIsHeadFree, Bool.and_eq_true] at h
    have h₁ := definedWithPowers_withHeadInterpretation E A h.1
    have h₂ := definedWithPowers_withHeadInterpretation E A h.2
    have h₃ := evalWithPowers_withHeadInterpretation E A h.1
    have h₄ := evalWithPowers_withHeadInterpretation E A h.2
    simp only [ConditionHoldsWithPowers, h₁, h₂, h₃, h₄] at h'
    exact h'
  | .defined a, h, h' => (definedWithPowers_withHeadInterpretation E A h).1 h'
  | .int a, h, h' | .nint a, h, h' | .rat a, h, h' | .nrat a, h, h' => by
    have h₁ := definedWithPowers_withHeadInterpretation E A (e := a) h
    have h₃ := evalWithPowers_withHeadInterpretation E A (e := a) h
    simp only [ConditionHoldsWithPowers, h₁, h₃] at h'
    exact h'

variable {x N : String} {cs : List Condition} {F H g κe e : Expr}

theorem headFree_excludedExpressionsNonzero : ∀ {es : List Expr}, headFree F = true → es.all headFree = true →
    headFree (undefinedAtZerosOf F es) = true
  | [], h, _ => h
  | e :: es, h, h' => by
    simp only [List.all_cons, Bool.and_eq_true] at h'
    simp only [undefinedAtZerosOf, headFree, headFree_excludedExpressionsNonzero h h'.2, h'.1, Bool.and_self]

/-- A substitution rule without heads holds over ℝ with every open part if it holds over ℝ. -/
theorem substitutionHoldsForAllExponents_withHeadInterpretation (hc : cs.all conditionIsHeadFree = true) (hF : headFree F = true)
    (hH : headFree H = true) (hg : headFree g = true) (hκ : headFree κe = true)
    (h : SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real x cs F (.app2 .mul κe (.var N)) [(N, H)]
      [(N, g)]) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) x cs F
      (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  intro env hcs t hF'
  have hG : headFree (.app2 .mul κe (.var N)) = true := by simp only [headFree, hκ, Bool.and_self]
  have hs : ∀ m v, substitutedValueAtWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env [(N, g)] x m v =
      substitutedValueAtWithPowers FieldInterpretation.real PowerExtension.real env [(N, g)] x m v := fun m v => by
    unfold substitutedValueAtWithPowers
    by_cases hm : m = N
    · simp only [hm, List.lookup, beq_self_eq_true]
      exact evalWithPowers_withHeadInterpretation E _ hg
    · simp only [List.lookup, beq_false_of_ne hm]
  have hS : ∀ Φ v, assignmentWithSubstitutedIntegralValuesWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env [N] [(N, g)] Φ x v =
      assignmentWithSubstitutedIntegralValuesWithPowers FieldInterpretation.real PowerExtension.real env [N] [(N, g)] Φ x v := fun Φ v => by
    simp only [assignmentWithSubstitutedIntegralValuesWithPowers, hs]
  obtain ⟨h₁, h₂⟩ := h env (fun c hc' => conditionHoldsWithPowers_withHeadInterpretation E _ (List.all_eq_true.1 hc c hc') (hcs c hc')) t
    (hF'.mono fun v => (definedWithPowers_withHeadInterpretation E _ hF).1)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain ⟨h₃, h₄⟩ := h₁ i hi
    obtain rfl := List.mem_singleton.1 hi
    refine ⟨h₃.mono fun v hv g' hg' => ?_, ?_⟩
    · obtain rfl : g = g' := by simpa using hg'
      exact (definedWithPowers_withHeadInterpretation E _ hg).2 (hv _ hg')
    · rw [hs]
      exact h₄.mono fun v => (definedWithPowers_withHeadInterpretation E _ hH).2
  · obtain ⟨h₃, h₄⟩ := h₂ Φ fun i hi => by
      have := hΦ i hi
      obtain rfl := List.mem_singleton.1 hi
      rwa [hs, evalWithPowers_withHeadInterpretation E _ hH] at this
    have hG' : ∀ v, evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (assignmentWithSubstitutedIntegralValuesWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env [N] [(N, g)] Φ x v)
        (.app2 .mul κe (.var N)) = evalWithPowers FieldInterpretation.real PowerExtension.real
          (assignmentWithSubstitutedIntegralValuesWithPowers FieldInterpretation.real PowerExtension.real env [N] [(N, g)] Φ x v)
          (.app2 .mul κe (.var N)) := fun v => by rw [hS, evalWithPowers_withHeadInterpretation E _ hG]
    constructor
    · filter_upwards [h₃] with v hv
      change DefinedWithPowers _ _ (assignmentWithSubstitutedIntegralValuesWithPowers _ _ env [N] _ Φ x v) _
      rw [hS]
      exact (definedWithPowers_withHeadInterpretation E _ hG).2 hv
    · rw [evalWithPowers_withHeadInterpretation E _ hF]
      exact h₄.congr_of_eventuallyEq (.of_forall hG')

/-- The same for a rule that leaves out the zeros of `e`. -/
theorem excludedPointsAreIsolated_and_substitutionHolds_withHeadInterpretation (hc : cs.all conditionIsHeadFree = true) (hF : headFree F = true)
    (hH : headFree H = true) (hg : headFree g = true) (hκ : headFree κe = true)
    (he : headFree e = true)
    (h : ExcludedPointsAreIsolatedForAllExponents FieldInterpretation.real PowerExtension.real x cs F [e] ∧
      SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real x cs (undefinedAtZerosOf F [e]) (.app2 .mul κe (.var N))
        [(N, H)] [(N, g)]) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) x cs F [e] ∧
      SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) x cs (undefinedAtZerosOf F [e])
        (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  refine ⟨fun env hcs t hF' e' he' => ?_, substitutionHoldsForAllExponents_withHeadInterpretation E hc
    (headFree_excludedExpressionsNonzero hF (by simp [he])) hH hg hκ h.2⟩
  obtain rfl := List.mem_singleton.1 he'
  simp only [definedWithPowers_withHeadInterpretation E _ he, evalWithPowers_withHeadInterpretation E _ he]
  exact h.1 env (fun c hc' => conditionHoldsWithPowers_withHeadInterpretation E _ (List.all_eq_true.1 hc c hc') (hcs c hc')) t
    (hF'.mono fun v => (definedWithPowers_withHeadInterpretation E _ hF).1) _ he'

end OSR.FractionalPower
