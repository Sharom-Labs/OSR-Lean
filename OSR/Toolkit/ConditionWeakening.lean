module

public import OSR.HeadSemantics

@[expose] public section

/-! # Transport calculus proofs to stronger conditions

Only the `conditions` field changes. In particular, the excluded points and cuts are not
recomputed, and the proofs that they leave enough points are transported too.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
  {P : PowerExtension I} {strong weak : List Condition}

/-- Implication of the conditions, with definedness interpreted in the same model on both sides. -/
def ConditionsImply (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (strong weak : List Condition) : Prop :=
  ∀ env, (∀ c ∈ strong, ConditionHoldsWithPowers I P env c) →
    ∀ c ∈ weak, ConditionHoldsWithPowers I P env c

theorem ConditionsImply.of_subset (h : weak ⊆ strong) : ConditionsImply I P strong weak :=
  fun _ hs _ hc => hs _ (h hc)

private theorem ConditionsImply.transport (h : ConditionsImply I P strong weak)
    {Q : (String → 𝕜) → Prop}
    (proof : ∀ env, (∀ c ∈ weak, ConditionHoldsWithPowers I P env c) → Q env) :
    ∀ env, (∀ c ∈ strong, ConditionHoldsWithPowers I P env c) → Q env :=
  fun env hs => proof env (h env hs)

theorem ReductionHoldsForAllExponents.of_implied_conditions {x : String} {F G : Expr}
    {ints : List (String × Expr)} (h : ConditionsImply I P strong weak)
    (proof : ReductionHoldsForAllExponents I P x weak F G ints) :
    ReductionHoldsForAllExponents I P x strong F G ints := h.transport proof

theorem AntiderivativeHoldsForAllExponents.of_implied_conditions {x : String} {F G : Expr}
    (h : ConditionsImply I P strong weak) (proof : AntiderivativeHoldsForAllExponents I P x weak F G) :
    AntiderivativeHoldsForAllExponents I P x strong F G := h.transport proof

theorem SubstitutionHoldsForAllExponents.of_implied_conditions {x : String} {F G : Expr}
    {ints subs : List (String × Expr)} (h : ConditionsImply I P strong weak)
    (proof : SubstitutionHoldsForAllExponents I P x weak F G ints subs) :
    SubstitutionHoldsForAllExponents I P x strong F G ints subs := h.transport proof

end OSR.FractionalPower

namespace OSR.Calculus

open OSR OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
  {P : PowerExtension I} {r : CalculusRule} {cs : List Condition}

private theorem holdsForIntegrand_of_implied_conditions {F : Expr}
    (h : ConditionsImply I P r.conditions cs)
    (proof : ({r with conditions := cs}).HoldsForIntegrandWithPowers I P F) :
    r.HoldsForIntegrandWithPowers I P F := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers] at proof ⊢
  split <;> simp_all only [] <;> exact h.transport proof

private theorem holdsAwayFromExcludedPoints_of_implied_conditions
    (h : ConditionsImply I P r.conditions cs)
    (proof : ({r with conditions := cs}).HoldsAwayFromExcludedPointsWithPowers I P) :
    r.HoldsAwayFromExcludedPointsWithPowers I P := by
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers] at proof ⊢
  split <;> simp_all only []
  · exact holdsForIntegrand_of_implied_conditions h proof
  · exact ⟨h.transport proof.1, holdsForIntegrand_of_implied_conditions h proof.2⟩

theorem CalculusRule.HoldsForAllExponents.real_of_implied_conditions
    (h : ConditionsImply FieldInterpretation.real PowerExtension.real r.conditions cs)
    (proof : ({r with conditions := cs}).HoldsForAllExponents .real) : r.HoldsForAllExponents .real := by
  simp only [CalculusRule.HoldsForAllExponents] at proof ⊢
  split <;> simp_all only [] <;> exact h.transport proof

theorem CalculusRule.HoldsForAllExponents.complex_of_implied_conditions
    (h : ConditionsImply FieldInterpretation.complex PowerExtension.complex r.conditions cs)
    (proof : ({r with conditions := cs}).HoldsForAllExponents .complex) : r.HoldsForAllExponents .complex := by
  simp only [CalculusRule.HoldsForAllExponents] at proof ⊢
  split <;> simp_all only [] <;> exact h.transport proof

theorem CalculusRule.HoldsForAllExponentsWithHeads.real_of_implied_conditions {hs : List HeadSemantics}
    (h : ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs →
      ConditionsImply _ (PowerExtension.realWithHeads E) r.conditions cs)
    (proof : CalculusRule.HoldsForAllExponentsWithHeads hs ({r with conditions := cs}) .real) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .real := by
  refine ⟨proof.1, fun E he => ?_⟩
  have w := proof.2 E he
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers] at w ⊢
  split <;> simp_all only []
  · exact holdsAwayFromExcludedPoints_of_implied_conditions (h E he) w
  · exact ⟨(h E he).transport w.1, holdsAwayFromExcludedPoints_of_implied_conditions
      (r := r.awayFromBranchCuts _) (h E he) w.2⟩

theorem CalculusRule.HoldsForAllExponentsWithHeads.complex_of_implied_conditions {hs : List HeadSemantics}
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
      ConditionsImply _ (PowerExtension.complexWithHeads E) r.conditions cs)
    (proof : CalculusRule.HoldsForAllExponentsWithHeads hs ({r with conditions := cs}) .complex) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .complex := by
  refine ⟨proof.1, fun E he => ?_⟩
  have w := proof.2 E he
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers] at w ⊢
  split <;> simp_all only []
  · exact holdsAwayFromExcludedPoints_of_implied_conditions (h E he) w
  · exact ⟨(h E he).transport w.1, holdsAwayFromExcludedPoints_of_implied_conditions
      (r := r.awayFromBranchCuts _) (h E he) w.2⟩

end OSR.Calculus
