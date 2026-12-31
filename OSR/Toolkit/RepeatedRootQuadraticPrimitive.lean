module

public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section

/-! # The quadratic primitive at a repeated root

If `Q = a + b x + c x²` has zero discriminant, then `(Q')² = 4 c Q`.
Consequently the derivative of `Q' Q^p` is `2 c (2 p + 1) Q^p`,
without splitting a fractional power of a product into separate powers.
-/

namespace OSR.Toolkit.RepeatedRootPrimitive

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev affine := add (v "d") (mul (v "e") (v "x"))
abbrev q := add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (z 2)))
abbrev dq := add (v "b") (mul (mul (z 2) (v "c")) (v "x"))
abbrev twiceOrderPlusOne (p : Expr) := add (mul (z 2) p) (z 1)
abbrev disc := add (.pow (v "b") (z 2)) (mul (mul (z (-4)) (v "a")) (v "c"))
abbrev divisor (p : Expr) := mul (mul (z 2) (v "c")) (twiceOrderPlusOne p)
abbrev scale (p : Expr) := Expr.pow (divisor p) (z (-1))
abbrev boundary (m p : Expr) := mul (scale p) (mul (.pow affine m) (mul dq (.pow q p)))
abbrev weight (m p : Expr) := mul (z (-1)) (mul (mul m (v "e")) (scale p))
abbrev residual (m p : Expr) := mul (.pow affine (add m (z (-1)))) (mul dq (.pow q p))

/-- Differentiate the repeated-root primitive's numerator without factoring the power. -/
theorem primitive_numerator_derivative {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) {a b c p t : 𝕜}
    (hd : b^2 = 4*a*c) (hq : P.powDefined (a+b*t+c*t^2) p) :
    HasDerivAt (fun w => (b+2*c*w) * P.pow (a+b*w+c*w^2) p)
      (2*c*(2*p+1) * P.pow (a+b*t+c*t^2) p) t := by
  let Q := a+b*t+c*t^2
  let D := b+2*c*t
  have hq0 : Q ≠ 0 := L.pow.ne_zero _ _ hq
  have hDQ : D^2 = 4*c*Q := by
    dsimp [D, Q]
    linear_combination hd
  have dQ := L.pow.hasDerivAt_comp (f := fun w => a+b*w+c*w^2) hq (hasDerivAt_trinomial a b c t)
  have dD : HasDerivAt (fun w => b+2*c*w) (2*c) t :=
    by simpa using ((hasDerivAt_id t).const_mul (2*c)).const_add b
  convert dD.mul dQ using 1
  change 2*c*(2*p+1) * P.pow Q p = 2*c*P.pow Q p + D*(p*P.pow Q (p-1)*D)
  rw [L.pow.pow_sub_one p hq0]
  rw [show D*(p*(P.pow Q p / Q)*D) = D^2*(p*(P.pow Q p / Q)) by ring, hDQ]
  field_simp
  ring

/-- Integration by parts using the repeated-root quadratic primitive. -/
theorem power_product {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {cs : List Condition}
    (hc' : ∀ env, AllConditionsHold I P env cs →
      env "b" ^ 2 = 4 * env "a" * env "c" ∧ (2 * env "c") * (2 * env "p" + 1) ≠ 0) :
    ReductionHoldsForAllExponents I P "x" cs (mul (.pow affine (v "m")) (.pow q (v "p")))
      (add (boundary (v "m") (v "p")) (mul (weight (v "m") (v "p")) (v "I1")))
      [("I1", residual (v "m") (v "p"))] := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t ht => ?_
  let K := L.pow
  let A := fun x => env "d" + env "e" * x
  let Q := fun x => env "a" + env "b" * x + env "c" * x ^ 2
  let D := fun x => env "b" + 2 * env "c" * x
  let m := env "m"
  let p := env "p"
  let J := (2 * env "c") * (2 * p + 1)
  obtain ⟨hd, hJ⟩ := hc' env hc
  have ha : P.powDefined (A t) m := by simpa [A, m, exprValue, Function.update] using ht.1.2.2
  have hq : P.powDefined (Q t) p := by simpa [Q, p, exprValue, Function.update] using ht.2.2.2
  have ha' := K.defined_add_neg_one ha
  have dA := K.hasDerivAt_affine_pow_sub_one ha
  have dDQ : HasDerivAt (fun x => D x * P.pow (Q x) p) (J * P.pow (Q t) p) t :=
    primitive_numerator_derivative L hd hq
  have d := (dA.mul dDQ).const_mul J⁻¹
  refine ⟨J⁻¹ * ((m * P.pow (A t) (m - 1) * env "e") * (D t * P.pow (Q t) p) +
      P.pow (A t) m * (J * P.pow (Q t) p)), ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [exprValue, Function.update, A, Q, D, m, p, J] using d
  · exact L.hasDerivAt_zero_of_isConstantCoefficient (by decide) _ _
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, ha, hq, hJ, A, Q, m, p]
  · simp [TermIsDefined, exprValue, Function.update, hJ]
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, ha', hq, A, Q, m, p]
  · simp only [exprValue, Function.update, String.reduceEq, dite_true, dite_false,
      Int.cast_one, Int.cast_neg, Int.cast_ofNat, zpow_neg, zpow_ofNat, pow_one, Q, A, D, p, m, J]
    rw [← sub_eq_add_neg]
    generalize hz : 2 * env "c" * (2 * env "p" + 1) = j at hJ ⊢
    field_simp
    ring

/-- When the linear and quadratic coefficients both vanish, carry the constant power out unchanged. -/
theorem at_constant_quadratic {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" [.eq (v "b") (z 0), .eq (v "c") (z 0)]
      (mul (.pow affine (v "m")) (.pow q (v "p")))
      (mul (.pow (v "a") (v "p")) (v "I1")) [("I1", .pow affine (v "m"))] := by
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t ht => ?_
  have h : env "b" = 0 ∧ env "c" = 0 := by
    simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
  have hq : P.powDefined (env "a") (env "p") := by
    simpa [exprValue, Function.update, h.1, h.2] using ht.self_of_nhds.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [AllIntegrandsDefined] using ht.self_of_nhds.1
  · simp [TermIsDefined, exprValue, Function.update, hq]
  · simpa [exprValue, Function.update] using hasDerivAt_const t (P.pow (env "a") (env "p"))
  · simp [exprValue, Function.update, h.1, h.2, mul_comm]

end OSR.Toolkit.RepeatedRootPrimitive
