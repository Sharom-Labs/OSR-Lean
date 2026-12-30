module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Extract the magnitude of a scaled monomial at nonintegral real order

A defined real power of nonintegral order has a positive base. Thus
`(s*x)^p = |s|^p*|x|^p` wherever the source has a value. Keep the other
factors unchanged, even when the older residual would rationalize
an affine inverse and introduce a removable pole.

There are two source shapes: one with a single weight, and one with
several factors written as a left-associated product. The second
lemma transports the first across associativity in the value and
definedness readings. It does not reassociate the rule’s stored body.
In both shapes, the remaining weights keep their original domains.
-/

namespace OSR.Toolkit.RealMonomialMagnitude

open OSR.Calculus OSR.FractionalPower Filter Topology

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev squareExpr (A : Expr) := Expr.pow A (z 2)
abbrev inv (A : Expr) := Expr.pow A (z (-1))
abbrev root (A : Expr) := Expr.app2 .root A (z 2)
abbrev absE := Expr.app1 .abs
abbrev x := v "x"
abbrev mono (s p : String) := Expr.pow (mul (v s) x) (v p)
abbrev normalized (p : String) := Expr.pow (absE x) (v p)
abbrev result (s p : String) := mul (.pow (absE (v s)) (v p)) (v "I1")
abbrev tests (p : String) := [Condition.nint (v p)]
abbrev quadratic (full : Bool) := add (if full then add (v "a") (mul (v "b") x) else v "a") (mul (v "c") (squareExpr x))
abbrev radicalWeight := inv (root (quadratic true))
abbrev affineWeight := Expr.pow (add (v "d") (mul (v "e") x)) (v "m")
abbrev binomialWeight := Expr.pow (quadratic false) (v "p")

/-- A defined positive product equals the product of the two magnitudes. -/
theorem positive_product_magnitude {u w p : ℝ} (h : 0 < u*w) :
    0 < |u| ∧ 0 < |w| ∧ |u| ^ p * |w| ^ p = (u*w) ^ p := by
  have hn := h.ne'
  have hu := abs_pos.2 (left_ne_zero_of_mul hn)
  have hw := abs_pos.2 (right_ne_zero_of_mul hn)
  exact ⟨hu, hw, by rw [← Real.mul_rpow hu.le hw.le, ← abs_mul, abs_of_pos h]⟩

/-- No sign guard is needed on the scale; definedness of the source supplies positivity. -/
theorem holds (W : Expr) (s p : String) (hs : s ≠ "x") (hp : p ≠ "x")
    (hsI : s ≠ "I1") (hpI : p ≠ "I1")
    (hl : isLinearInIntegrals "x" ["I1"] (result s p) = true) :
    ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" (tests p)
      (mul (mono s p) W) (result s p) [("I1", mul (normalized p) W)] := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination hl fun env hc t ht => ?_
  let ρ := Function.update env "x" t
  have hn : ¬ ∃ k : ℤ, env p = k := by
    simpa [tests, v, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  have hsrc : PowerExtension.real.powDefined (env s * t) (env p) ∧ TermIsDefined FieldInterpretation.real PowerExtension.real ρ W := by
    simpa [mul, mono, x, v, TermIsDefined, Expr.closed, exprValue, ρ, Function.update_of_ne hs,
      Function.update_of_ne hp, Function.update_self] using ht
  have hcases : 0 < env s*t ∨ (env s*t ≠ 0 ∧ ∃ k : ℤ, env p = k) := hsrc.1
  have hpos : 0 < env s * t := hcases.resolve_right fun h => hn h.2
  obtain ⟨ha, hb, hvalue⟩ := positive_product_magnitude (p := env p) hpos
  refine ⟨?_, ?_, ?_⟩
  · simpa [mul, AllIntegrandsDefined, normalized, absE, v, x, TermIsDefined, Expr.closed, exprValue, ρ,
      Function.update_of_ne hp, Function.update_self, real_abs_defined, real_interpretation_abs_eq, real_pow_defined_iff] using
      And.intro (Or.inl hb : PowerExtension.real.powDefined |t| (env p)) hsrc.2
  · simpa [result, mul, absE, v, TermIsDefined, Expr.closed, exprValue, assignmentWithIntegrals, hsI, hpI, real_abs_defined, real_interpretation_abs_eq, real_pow_defined_iff] using
      (Or.inl ha : PowerExtension.real.powDefined |env s| (env p))
  · have he : (|env s| ^ env p) * ((|t| ^ env p) * exprValue FieldInterpretation.real PowerExtension.real ρ W) =
        ((env s*t)^env p) * exprValue FieldInterpretation.real PowerExtension.real ρ W := by
      rw [← mul_assoc, hvalue]
    simpa [mono, normalized, result, mul, absE, v, x, exprValue, assignmentWithIntegrals,
      Function.update_of_ne hs, Function.update_of_ne hp, Function.update_self, hsI, hpI, ρ, real_interpretation_abs_eq, Toolkit.real_pow_eq] using he

/-- Transport the same extraction across a left-associated product. -/
theorem holds_product (U V : Expr) (s p : String) (hs : s ≠ "x") (hp : p ≠ "x")
    (hsI : s ≠ "I1") (hpI : p ≠ "I1") (hl : isLinearInIntegrals "x" ["I1"] (result s p) = true) :
    ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" (tests p)
      (mul (mul (mono s p) U) V) (result s p) [("I1", mul (mul (normalized p) U) V)] := by
  intro env hc t ht
  have h := holds (mul U V) s p hs hp hsI hpI hl env hc t
    (ht.mono fun _ h => by simpa [mul, DefinedWithPowers, and_assoc] using h)
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · simpa only [List.mem_singleton, forall_eq, mul, DefinedWithPowers, and_assoc] using h.1
  · have hΦ' := h.2 Φ (by simpa only [List.mem_singleton, forall_eq, mul, evalWithPowers, mul_assoc] using hΦ)
    exact ⟨hΦ'.1, by simpa only [mul, evalWithPowers, mul_assoc, List.map_cons, List.map_nil] using hΦ'.2⟩

/-- Resultant in the written selector for the binomial-weighted rule. -/
abbrev realMonomialFirstResultant := add (mul (v "c") (squareExpr (v "d"))) (mul (v "a") (squareExpr (v "e")))
/-- Discriminant in the written selector for the radical-weighted rule. -/
abbrev realMonomialDiscriminant := add (squareExpr (v "b")) (mul (mul (mul (z (-1)) (z 4)) (v "a")) (v "c"))

end OSR.Toolkit.RealMonomialMagnitude
