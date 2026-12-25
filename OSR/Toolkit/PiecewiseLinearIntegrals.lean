module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-!
# Rules for piecewise linear functions with two integrals, and powers of a function

`InterpretationLaws.reductionHolds_of_hasDerivAt_two_integrals` is `InterpretationLaws.reductionHolds_of_hasDerivAt_one_integral` for a result `A + c₁ ∫ H₁ + c₂ ∫ H₂`. `InterpretationLaws.pow_shift` has the powers
that differ by one from a power with a value.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem InterpretationLaws.reductionHolds_of_hasDerivAt_two_integrals (L : InterpretationLaws I P) {x m n : String} {cs : List Condition} {F G H K : Expr}
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) F) → ∃ (A : 𝕜 → 𝕜) (A' c d : 𝕜),
        HasDerivAt A A' t ∧
        exprValue I P (Function.update env x t) F = A' + c * exprValue I P (Function.update env x t) H +
          d * exprValue I P (Function.update env x t) K ∧
        ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) H ∧ TermIsDefined I P (Function.update env x v) K ∧
          ∀ Φ : String → 𝕜 → 𝕜, TermIsDefined I P (assignmentWithIntegralValues env [m, n] Φ x v) G ∧
          exprValue I P (assignmentWithIntegralValues env [m, n] Φ x v) G = A v + c * Φ m v + d * Φ n v) :
    ReductionHoldsForAllExponents I P x cs F G [(m, H), (n, K)] := by
  intro env hc t hF
  obtain ⟨A, A', c, d, hA, e, hG⟩ := h env (L.allConditionsHold_of_conditions hc) t (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hG.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hv.2.2 Φ).1, ?_⟩⟩
  · rcases List.mem_cons.1 hi with rfl | hi
    · exact hG.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.1
    · obtain rfl := List.mem_singleton.1 hi
      exact hG.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.2.1
  · have h1 := (hA.add ((hΦ (m, H) (by simp)).const_mul c)).add ((hΦ (n, K) (by simp)).const_mul d)
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ H).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ K).1, ← e, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1] at h1
    exact h1.congr_of_eventuallyEq (hG.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (hv.2.2 Φ).2)

theorem InterpretationLaws.pow_shift (L : InterpretationLaws I P) {y p : 𝕜} (h : P.powDefined y p) :
    y ≠ 0 ∧ P.powDefined y (p + 1) ∧ P.powDefined y (p + -1) ∧ P.pow y (p + 1) = P.pow y p * y ∧
      P.pow y (p + -1) = P.pow y p * y⁻¹ := by
  have h0 := L.pow.ne_zero _ _ h
  have i1 := L.pow.shift_defined _ _ 1 h
  have i2 := L.pow.shift_defined _ _ (-1) h
  have i3 := L.pow.pow_add_int y p 1 h0
  have i4 := L.pow.pow_add_int y p (-1) h0
  push_cast at i1 i2 i3 i4
  exact ⟨h0, i1, i2, by simpa using i3, by simpa using i4⟩

end OSR.Toolkit
