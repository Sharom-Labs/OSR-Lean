module

public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

/-! # Integration with a stationary affine factor

A zero slope makes a powered affine factor constant. The residual integral
keeps the remaining written factors, and definedness of the constant comes
from the original integrand. No assumption on the intercept is added.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With zero affine slope, the entire powered factor can leave the integral.
Its definedness comes from the unchanged source, not a new guard on the intercept. -/
theorem InterpretationLaws.reduction_holds_pull_constant_affine_power
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {p H : Expr}
    (hp : ∀ (env : String → 𝕜) u, TermIsDefined I P (Function.update env "x" u) p = TermIsDefined I P env p)
    (hv : ∀ (env : String → 𝕜) u, exprValue I P (Function.update env "x" u) p = exprValue I P env p)
    (hpHole : containsNoIntegral ["I1"] (.pow (.var "d") p) = true) :
    ReductionHoldsForAllExponents I P "x" [.eq (.var "e") (.int 0)]
      (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) p) H)
      (.app2 .mul (.pow (.var "d") p) (.var "I1")) [("I1", H)] := by
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, hpHole⟩ fun env hc t ht => ?_
  have ht := ht.self_of_nhds
  have he : env "e" = 0 := by simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
  simp only [TermIsDefined, exprValue, Expr.closed, hp, hv, he, Function.update_of_ne, Function.update_self,
    String.reduceEq, ne_eq, not_false_eq_true, zero_mul, add_zero, true_and, false_and, false_or] at ht
  refine ⟨⟨ht.2, trivial⟩, ?_, ?_, ?_⟩
  · simpa [TermIsDefined, exprValue, hp, hv, Expr.closed, Function.update_of_ne] using ht.1
  · simpa [exprValue, hv, Expr.closed, Function.update_of_ne, String.reduceEq] using
      (hasDerivAt_const t (exprValue I P env (.pow (.var "d") p)))
  · simp [exprValue, hv, Expr.closed, Function.update_of_ne, he, String.reduceEq]

/-- The same extraction for a left-associated product of three factors. -/
theorem InterpretationLaws.reduction_holds_pull_constant_affine_power_from_product
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {p A B : Expr}
    (hp : ∀ (env : String → 𝕜) u, TermIsDefined I P (Function.update env "x" u) p = TermIsDefined I P env p)
    (hv : ∀ (env : String → 𝕜) u, exprValue I P (Function.update env "x" u) p = exprValue I P env p)
    (hpHole : containsNoIntegral ["I1"] (.pow (.var "d") p) = true) :
    ReductionHoldsForAllExponents I P "x" [.eq (.var "e") (.int 0)]
      (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) p) A) B)
      (.app2 .mul (.pow (.var "d") p) (.var "I1")) [("I1", .app2 .mul A B)] := by
  intro env hc t ht
  have h := L.reduction_holds_pull_constant_affine_power (H := .app2 .mul A B) hp hv hpHole env hc t
    (ht.mono fun _ hv => by simpa only [DefinedWithPowers, and_assoc] using hv)
  exact ⟨h.1, fun Φ hΦ => ⟨(h.2 Φ hΦ).1, by simpa only [evalWithPowers, mul_assoc] using (h.2 Φ hΦ).2⟩⟩

end OSR.Toolkit

namespace OSR.Toolkit.StationaryDenominator

open OSR.Calculus OSR.FractionalPower Filter Topology

abbrev mul := Expr.app2 .mul
abbrev inv (B : Expr) : Expr := .pow B (.int (-1))

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rewritten coefficient inherits the original factor's value and definedness. -/
structure Transport (cs : List Condition) (F C : Expr) : Prop where
  preserves : ∀ (env : String → 𝕜), AllConditionsHold I P env cs → ∀ x : 𝕜,
    TermIsDefined I P (Function.update env "x" x) F →
      TermIsDefined I P (Function.update env "x" x) C ∧
      exprValue I P (Function.update env "x" x) C = exprValue I P (Function.update env "x" x) F
  stationary : ∀ (env : String → 𝕜), AllConditionsHold I P env cs → ∀ x : 𝕜,
    exprValue I P (Function.update env "x" x) C = exprValue I P env C

/-- Move the stationary inverse outside an integral with a remaining denominator. -/
theorem pull_product_inverse (L : InterpretationLaws I P) {cs : List Condition} {N F C B : Expr}
    (h : Transport (I := I) (P := P) cs F C) (hC : containsNoIntegral ["I1"] (inv C) = true) :
    ReductionHoldsForAllExponents I P "x" cs (mul N (inv (mul F B)))
      (mul (inv C) (.var "I1")) [("I1", mul N (inv B))] := by
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, hC⟩ fun env hc t ht => ?_
  let ρ := Function.update env "x" t
  have hsrc : TermIsDefined I P ρ N ∧ (TermIsDefined I P ρ F ∧ TermIsDefined I P ρ B) ∧
      exprValue I P ρ F ≠ 0 ∧ exprValue I P ρ B ≠ 0 := by
    simpa [TermIsDefined, exprValue, Expr.closed, ρ] using ht.self_of_nhds
  obtain ⟨hdef, hval⟩ := h.preserves env hc t hsrc.2.1.1
  have hn : exprValue I P (Function.update env "x" t) C ≠ 0 := by simpa only [hval] using hsrc.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [AllIntegrandsDefined, TermIsDefined, exprValue, Expr.closed] using
      ⟨hsrc.1, hsrc.2.1.2, hsrc.2.2.2⟩
  · simp [TermIsDefined, exprValue, Expr.closed, hdef, hn]
  · simpa [exprValue, h.stationary env hc] using hasDerivAt_const t (exprValue I P env C)⁻¹
  · simp [exprValue, hval, mul_comm, mul_left_comm, mul_assoc]

/-- The same extraction for three factors written left-associated in the denominator. -/
theorem pull_left_associated_inverse (L : InterpretationLaws I P) {cs : List Condition} {N F C B D : Expr}
    (h : Transport (I := I) (P := P) cs F C) (hC : containsNoIntegral ["I1"] (inv C) = true) :
    ReductionHoldsForAllExponents I P "x" cs (mul N (inv (mul (mul F B) D)))
      (mul (inv C) (.var "I1")) [("I1", mul N (inv (mul B D)))] := by
  intro env hc t ht
  have h₁ := pull_product_inverse (N := N) (B := mul B D) L h hC env hc t
    (ht.mono fun _ hv => by simpa only [DefinedWithPowers, evalWithPowers, mul_assoc, and_assoc] using hv)
  exact ⟨h₁.1, fun Φ hΦ => ⟨(h₁.2 Φ hΦ).1, by
    simpa only [evalWithPowers, mul_assoc] using (h₁.2 Φ hΦ).2⟩⟩

/-- Move the stationary inverse outside an integral with no remaining denominator. -/
theorem pull_inverse (L : InterpretationLaws I P) {cs : List Condition} {N F C : Expr}
    (h : Transport (I := I) (P := P) cs F C) (hC : containsNoIntegral ["I1"] (inv C) = true) :
    ReductionHoldsForAllExponents I P "x" cs (mul N (inv F)) (mul (inv C) (.var "I1")) [("I1", N)] := by
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, hC⟩ fun env hc t ht => ?_
  let ρ := Function.update env "x" t
  have hsrc : TermIsDefined I P ρ N ∧ TermIsDefined I P ρ F ∧ exprValue I P ρ F ≠ 0 := by
    simpa [TermIsDefined, exprValue, Expr.closed, ρ] using ht.self_of_nhds
  obtain ⟨hdef, hval⟩ := h.preserves env hc t hsrc.2.1
  have hn : exprValue I P (Function.update env "x" t) C ≠ 0 := by simpa only [hval] using hsrc.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [AllIntegrandsDefined] using hsrc.1
  · simp [TermIsDefined, exprValue, Expr.closed, hdef, hn]
  · simpa [exprValue, h.stationary env hc] using hasDerivAt_const t (exprValue I P env C)⁻¹
  · simp [exprValue, hval, mul_comm]

/-- Convert the first affine factor to its intercept at zero slope. -/
theorem first_affine : Transport (I := I) (P := P) [.eq (.var "e") (.int 0)]
    (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "d") := by
  constructor
  · intro env hc x _
    have he : env "e" = 0 := by
      simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
    simp [TermIsDefined, exprValue, Function.update, he]
  · intro env _ x
    simp [exprValue, Function.update]

end OSR.Toolkit.StationaryDenominator
