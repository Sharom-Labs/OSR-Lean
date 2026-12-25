module

public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.TwoLocalFactors

@[expose] public section

/-!
# Results `C ∫ H₁ + ∫ H₂` with a constant `C` that is written with `x`

RUBI writes the remainder on division by `a + b x` as a function of `x`, although it is a constant.

* `InterpretationLaws.reduction_holds_const_mul_add_remainder`: the result is `C ∫ H₁ + ∫ H₂`;
* `InterpretationLaws.reduction_holds_remainder_add_const_mul`: the result is `∫ H₁ + C ∫ H₂`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {cs : List Condition}
  {F C H₁ H₂ : Expr} {n₁ n₂ : String}

theorem InterpretationLaws.reduction_holds_const_mul_add_remainder (L : InterpretationLaws I P)
    (hn : (n₁ ≠ "x" ∧ n₂ ≠ "x" ∧ n₁ ≠ n₂) ∧ containsNoIntegral [n₁, n₂] C = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      TermIsDefined I P (Function.update env "x" t) F → ∃ K : 𝕜, ∀ x : 𝕜,
        TermIsDefined I P (Function.update env "x" x) F →
          (TermIsDefined I P (Function.update env "x" x) H₁ ∧ TermIsDefined I P (Function.update env "x" x) H₂) ∧
            (TermIsDefined I P (Function.update env "x" x) C ∧ exprValue I P (Function.update env "x" x) C = K) ∧
              K * exprValue I P (Function.update env "x" x) H₁ + exprValue I P (Function.update env "x" x) H₂ =
                exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .add (.app2 .mul C (.var n₁)) (.var n₂))
      [(n₁, H₁), (n₂, H₂)] := by
  have h' := L.reduction_holds_of_two_locally_constant_factors (cs := cs) (F := F) (C₁ := C) (H₁ := H₁) (C₂ := .int 1) (H₂ := H₂)
    (n₁ := n₁) (n₂ := n₂) ⟨hn.1, hn.2, rfl⟩ fun env hc t hF => by
      obtain ⟨K, hK⟩ := h env hc t hF
      refine ⟨K, 1, .of_forall fun x hx => ?_⟩
      obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hK x hx
      exact ⟨h1, ⟨h2, trivial⟩, ⟨h3, Int.cast_one⟩, by rw [one_mul, h4]⟩
  intro env hc t hF
  obtain ⟨h1, h2⟩ := h' env hc t hF
  refine ⟨h1, fun Φ hΦ => ?_⟩
  simpa only [evalWithPowers, DefinedWithPowers, true_and, Int.cast_one, one_mul] using h2 Φ hΦ

theorem InterpretationLaws.reduction_holds_remainder_add_const_mul (L : InterpretationLaws I P)
    (hn : (n₁ ≠ "x" ∧ n₂ ≠ "x" ∧ n₁ ≠ n₂) ∧ containsNoIntegral [n₁, n₂] C = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      TermIsDefined I P (Function.update env "x" t) F → ∃ K : 𝕜, ∀ x : 𝕜,
        TermIsDefined I P (Function.update env "x" x) F →
          (TermIsDefined I P (Function.update env "x" x) H₁ ∧ TermIsDefined I P (Function.update env "x" x) H₂) ∧
            (TermIsDefined I P (Function.update env "x" x) C ∧ exprValue I P (Function.update env "x" x) C = K) ∧
              exprValue I P (Function.update env "x" x) H₁ + K * exprValue I P (Function.update env "x" x) H₂ =
                exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .add (.var n₁) (.app2 .mul C (.var n₂)))
      [(n₁, H₁), (n₂, H₂)] := by
  have h' := L.reduction_holds_of_two_locally_constant_factors (cs := cs) (F := F) (C₁ := .int 1) (H₁ := H₁) (C₂ := C) (H₂ := H₂)
    (n₁ := n₁) (n₂ := n₂) ⟨hn.1, rfl, hn.2⟩ fun env hc t hF => by
      obtain ⟨K, hK⟩ := h env hc t hF
      refine ⟨1, K, .of_forall fun x hx => ?_⟩
      obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hK x hx
      exact ⟨h1, ⟨trivial, h2⟩, ⟨Int.cast_one, h3⟩, by rw [one_mul, h4]⟩
  intro env hc t hF
  obtain ⟨h1, h2⟩ := h' env hc t hF
  refine ⟨h1, fun Φ hΦ => ?_⟩
  simpa only [evalWithPowers, DefinedWithPowers, true_and, Int.cast_one, one_mul] using h2 Φ hΦ

end OSR.Toolkit
