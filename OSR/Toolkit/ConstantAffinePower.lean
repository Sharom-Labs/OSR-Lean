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
