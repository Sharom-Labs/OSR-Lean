module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

/-! # Stationary factors of affine power products

Local source definedness carries through extraction. The slope alone
vanishes; the stationary powered factor keeps its original exponent and
its original interpretation.

In a product of three factors the written integrand may be parenthesized
in either order. The residual keeps the other two factors as a product,
without leaning on a simplifier to reassociate the source.
-/

namespace OSR.Toolkit.StationaryAffineProducts

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev v := Expr.var
abbrev z := Expr.int
abbrev secondBase := add (v "f") (mul (v "g") (v "x"))
abbrev secondSlopeZero : Condition := .eq (v "g") (z 0)
abbrev secondPower := Expr.pow secondBase (v "n")
abbrev secondConstant := Expr.pow (v "f") (v "n")

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Extract the middle affine power in a left-associated product. -/
theorem pull_second_affine_power (L : InterpretationLaws I P) {A B : Expr} :
    ReductionHoldsForAllExponents I P "x" [secondSlopeZero]
      (mul (mul A secondPower) B) (mul secondConstant (v "I1")) [("I1", mul A B)] := by
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t ht => ?_
  have hs : env "g" = 0 := by
    simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
  have h := ht.self_of_nhds
  refine ⟨⟨⟨h.1.1, h.2⟩, trivial⟩, ?_, ?_, ?_⟩
  · simpa [TermIsDefined, exprValue, Function.update, hs] using h.1.2
  · simpa [exprValue, Function.update] using hasDerivAt_const t (P.pow (env "f") (env "n"))
  · simp [exprValue, Function.update, hs, mul_left_comm, mul_comm, mul_assoc]

/-- Extract the last affine power when it is the right child of a product. -/
theorem pull_final_affine_power (L : InterpretationLaws I P) {A : Expr} :
    ReductionHoldsForAllExponents I P "x" [secondSlopeZero]
      (mul A secondPower) (mul secondConstant (v "I1")) [("I1", A)] := by
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t ht => ?_
  have hs : env "g" = 0 := by
    simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
  have h := ht.self_of_nhds
  refine ⟨⟨h.1, trivial⟩, ?_, ?_, ?_⟩
  · simpa [TermIsDefined, exprValue, Function.update, hs] using h.2
  · simpa [exprValue, Function.update] using hasDerivAt_const t (P.pow (env "f") (env "n"))
  · simp [exprValue, Function.update, hs, mul_comm]

/-- Extract the middle affine power from a right-associated product. -/
theorem pull_second_affine_power_from_right_product (L : InterpretationLaws I P) {A B : Expr} :
    ReductionHoldsForAllExponents I P "x" [secondSlopeZero]
      (mul A (mul secondPower B)) (mul secondConstant (v "I1")) [("I1", mul A B)] := by
  intro env hc t ht
  have h := pull_second_affine_power (A := A) (B := B) L env hc t
    (ht.mono fun _ hu => by simpa only [DefinedWithPowers, and_assoc] using hu)
  refine ⟨h.1, fun Φ hΦ => ⟨(h.2 Φ hΦ).1, ?_⟩⟩
  simpa only [evalWithPowers, mul_assoc] using (h.2 Φ hΦ).2

abbrev firstSlopeZero : Condition := .eq (v "e") (z 0)
abbrev firstPower := Expr.pow (add (v "d") (mul (v "e") (v "x"))) (v "m")
abbrev constantPair := mul (Expr.pow (v "d") (v "m")) secondConstant

/-- When both slopes vanish, extract their product in a single reduction.
Neither powered constant needs a new assumption on its intercept. -/
theorem pull_stationary_affine_pair (L : InterpretationLaws I P) {B : Expr} :
    ReductionHoldsForAllExponents I P "x" [firstSlopeZero, secondSlopeZero]
      (mul (mul firstPower secondPower) B) (mul constantPair (v "I1")) [("I1", B)] := by
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t ht => ?_
  have h : env "e" = 0 ∧ env "g" = 0 := by
    simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
  have hs := ht.self_of_nhds
  refine ⟨⟨hs.2, trivial⟩, ?_, ?_, ?_⟩
  · simpa [TermIsDefined, exprValue, Function.update, h.1, h.2] using hs.1
  · simpa [exprValue, Function.update] using
      hasDerivAt_const t (P.pow (env "d") (env "m") * P.pow (env "f") (env "n"))
  · simp [exprValue, Function.update, h.1, h.2]

/-- The second-root divisor measures the remaining affine factor's mismatch.
This identity needs no nonzero second slope or quadratic leading coefficient.
It is purely polynomial, so it neither combines nor reinterprets powers.
The equality also holds when the second factor is stationary. -/
theorem second_root_factorization {a b c d e f g : 𝕜} (he : e ≠ 0)
    (hfirst : c*d^2 - b*d*e + a*e^2 = 0)
    (hsecond : b*e*g - c*d*g - c*e*f = 0) (x : 𝕜) :
    e*g*(a + b*x + c*x^2) = c*(d + e*x)*(f + g*x) := by
  apply mul_left_cancel₀ he
  linear_combination g * hfirst + (d + e*x) * hsecond

end OSR.Toolkit.StationaryAffineProducts
