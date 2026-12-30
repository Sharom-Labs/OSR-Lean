module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section

/-! # Extract the constant term of a polynomial weight on a trinomial power

For `Q = a + b x^n + c x^s`, the derivative of `(d/a) x Q^(p+1)`
has a weight with constant term `d`. Subtract its two remaining coefficients
from the polynomial weight. The residual now has no constant term, without
dividing by `n+1` or any other expression in the orders.
-/

namespace OSR.Toolkit.TrinomialConstantTerm

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev v := Expr.var
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev sub := Expr.app2 .sub
abbrev qn := Expr.pow x (v "n")
abbrev qs := Expr.pow x (v "n2")
abbrev qt := Expr.pow x (v "n3")
abbrev base := add (add (v "a") (mul (v "b") qn)) (mul (v "c") qs)
abbrev powered := Expr.pow base (v "p")
abbrev ratio := mul (v "d") (.pow (v "a") (.int (-1)))
abbrev shifted := add (v "p") (.int 1)
abbrev primitive := mul (mul ratio x) (.pow base shifted)
abbrev correction := mul ratio
  (add (mul (mul (v "b") (add (.int 1) (mul (v "n") shifted))) qn)
       (mul (mul (v "c") (add (.int 1) (mul (v "n2") shifted))) qs))

/-- The first and second nonconstant terms can be absent; the cubic term is present. -/
def weight (hasLinear hasQuadratic : Bool) : Expr :=
  let w := v "d"
  let w := if hasLinear then add w (mul (v "e") qn) else w
  let w := if hasQuadratic then add w (mul (v "f") qs) else w
  add w (mul (v "g") qt)

/-- The polynomial without its constant term. The missing terms do not
introduce new parameters into the expression. -/
def tail (hasLinear hasQuadratic : Bool) : Expr :=
  let last := mul (v "g") qt
  let high := if hasQuadratic then add (mul (v "f") qs) last else last
  if hasLinear then add (mul (v "e") qn) high else high

abbrev interceptTest := Condition.ne (v "a") (.int 0)

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The residual reduction uses only the nonzero intercept, already present in the written selectors. -/
theorem reduction_holds (L : InterpretationLaws I P) {cs : List Condition} (ha : interceptTest ∈ cs)
    (e f : Bool) :
    ReductionHoldsForAllExponents I P "x" cs (mul (weight e f) powered)
      (add primitive (mul (.int 1) (v "I1"))) [("I1", mul (sub (tail e f) correction) powered)] := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_
  have cond {ls : List Condition} {q} (h : AllConditionsHold I P env ls) (hm : q ∈ ls) : ConditionHolds I P env q := by
    induction ls with
    | nil => simp at hm
    | cons c cs ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact h.1
      · exact ih h.2 hm
  have ha0 : env "a" ≠ 0 := by
    simpa [ConditionHolds, exprValue, interceptTest] using (cond hc ha).2.2
  let K := L.pow
  let Q := fun z => env "a" + env "b" * P.pow z (env "n") + env "c" * P.pow z (env "n2")
  let U := fun z => P.pow z (env "n")
  let V := fun z => P.pow z (env "n2")
  let p := env "p"
  let k := env "d" * (env "a")⁻¹
  have hn : P.powDefined t (env "n") := by
    simpa [TermIsDefined, exprValue, Expr.closed, Function.update] using hF.2.1.1.2.2.2
  have hs : P.powDefined t (env "n2") := by
    simpa [TermIsDefined, exprValue, Expr.closed, Function.update] using hF.2.1.2.2.2.2
  have hq : P.powDefined (Q t) p := by
    simpa [TermIsDefined, exprValue, Expr.closed, Function.update, Q, p] using hF.2.2.2
  have hshift := K.defined_add_one hq
  have htail : TermIsDefined I P (Function.update env "x" t) (tail e f) := by
    have hg := hF.1.2.2
    cases e <;> cases f <;> simp [tail, TermIsDefined, exprValue, Expr.closed, Function.update, hn, hs] at hg ⊢ <;> exact hg
  have hQ := (((K.hasDerivAt_pow_div hn).const_mul (env "b")).const_add (env "a")).add
      ((K.hasDerivAt_pow_div hs).const_mul (env "c"))
  have dQ := K.hasDerivAt_comp_div (f := Q) hshift hQ
  have dA := ((hasDerivAt_id' t).const_mul k).mul dQ
  have dcalc : HasDerivAt (fun z => k * z * P.pow (Q z) (p + 1))
      (k * (Q t + (p + 1) * (env "b" * (env "n" * U t) + env "c" * (env "n2" * V t))) * P.pow (Q t) p) t := by
    refine dA.congr_deriv ?_
    simp only [K.pow_add_one p (K.ne_zero _ _ hq), Q, U, V]
    have ht := K.ne_zero _ _ hn
    have hz := K.ne_zero _ _ hq
    dsimp [Q] at hz
    generalize (env "a" + env "b" * P.pow t (env "n") + env "c" * P.pow t (env "n2")) = z at hz ⊢
    field_simp
  refine ⟨k * (Q t + (p + 1) * (env "b" * (env "n" * U t) + env "c" * (env "n2" * V t))) * P.pow (Q t) p,
    ?_, ?_, ⟨?_, trivial, ?_⟩, ?_⟩
  · simpa [exprValue, Function.update, Q, k, p] using dcalc
  · simpa [exprValue] using hasDerivAt_const t (1 : 𝕜)
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, ha0, hn, hs, hshift, Q, p]
  · exact ⟨⟨htail, by simp [TermIsDefined, exprValue, Expr.closed, Function.update, ha0, hn, hs]⟩, hF.2⟩
  · have hd : k * env "a" = env "d" := by dsimp [k]; field_simp
    have hw : exprValue I P (Function.update env "x" t) (weight e f) =
        env "d" + exprValue I P (Function.update env "x" t) (tail e f) := by
      cases e <;> cases f <;> simp [weight, tail, exprValue, Function.update, add_assoc]
    simp only [exprValue, Function.update, String.reduceEq, dite_true, dite_false, zpow_neg, zpow_one, Int.cast_one, Q, U, V, p, k]
    rw [hw]
    change env "d" * (env "a")⁻¹ * env "a" = env "d" at hd
    linear_combination (P.pow (Q t) p) * hd

end OSR.Toolkit.TrinomialConstantTerm
