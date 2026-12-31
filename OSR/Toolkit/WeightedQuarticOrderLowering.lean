module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section

/-! # Lowering the quartic order without a leading-coefficient divisor

Differentiate the product of `x`, the scaled monomial power, and the
quartic power. Subtract the leading Euler term to leave a residual of
order one less with a weight of degree at most two. The same formula
applies when the quartic actually has degree two or zero.
-/

namespace OSR.Toolkit.WeightedQuarticOrderLowering

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev m := v "m"
abbrev p := v "p"
abbrev scale := mul d x
abbrev quartic := add (add a (mul b (.pow x (z 2)))) (mul c (.pow x (z 4)))
abbrev monomialPower := Expr.pow scale m
abbrev quarticPower := Expr.pow quartic p
abbrev source := mul monomialPower quarticPower
abbrev rate := add (add m (mul (z 4) p)) (z 1)
abbrev tests := [Condition.ne rate (z 0)]
abbrev reciprocal := Expr.pow rate (z (-1))
abbrev part := mul reciprocal (mul (mul x monomialPower) quarticPower)
abbrev weight := add (mul (z 4) a) (mul (mul (z 2) b) (.pow x (z 2)))
abbrev residual := mul (mul monomialPower (.pow quartic (add p (z (-1))))) weight
abbrev result := add part (mul (mul p reciprocal) (v "I1"))
abbrev integrals := [("I1", residual)]

local macro "read_lower" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [tests, source, part, residual, weight, reciprocal, rate, monomialPower,
    quarticPower, scale, quartic, a, b, c, d, m, p, x, v, z, add, mul,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, Function.update] $loc)

private theorem hasDerivAt_even_quartic {K : Type} [RCLike K] (a b c t : K) :
    HasDerivAt (fun u => a + b*u^2 + c*u^4) (2*b*t + 4*c*t^3) t := by
  have h := ((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul c)
  convert h using 1
  ring

/-- Retain both original bases and use only an integer shift in the residual. -/
theorem lower {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" tests source result integrals := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_
  read_lower at hc hF
  let U (u : K) := env "d" * u
  let Q (u : K) := env "a" + env "b"*u^2 + env "c"*u^4
  let k := (env "m" + 4*env "p" + 1)⁻¹
  obtain ⟨hU, hQ⟩ : P.powDefined (U t) (env "m") ∧ P.powDefined (Q t) (env "p") := hF
  have hU₀ := L.pow.ne_zero _ _ hU
  have hQ₀ := L.pow.ne_zero _ _ hQ
  have hdu := L.pow.hasDerivAt_comp_div hU ((hasDerivAt_id' t).const_mul (env "d"))
  have hdq := L.pow.hasDerivAt_comp_div hQ (hasDerivAt_even_quartic (env "a") (env "b") (env "c") t)
  have ht₀ : t ≠ 0 := (mul_ne_zero_iff.mp hU₀).2
  have hd₀ : env "d" ≠ 0 := (mul_ne_zero_iff.mp hU₀).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simpa [part, reciprocal, rate, monomialPower, quarticPower, scale, quartic, a, b, c, d, m, p,
      x, v, z, add, mul, exprValue, Expr.closed, Function.update, U, Q, k] using
      ((((hasDerivAt_id' t).fun_mul hdu).fun_mul hdq).const_mul k)
  · exact L.hasDerivAt_zero_of_isConstantCoefficient (by decide) env t
  · read_lower at ⊢
    exact ⟨⟨hc, hU, hQ⟩, hc, hU, L.pow.defined_add_neg_one hQ⟩
  · read_lower at ⊢
    have hq := L.pow.pow_add_neg_one (env "p") hQ₀
    dsimp [Q] at hq hQ₀
    rw [hq]
    dsimp [U, Q] at *
    generalize hz : env "a" + env "b" * t ^ 2 + env "c" * t ^ 4 = q at hQ₀ ⊢

    field_simp [hc, ht₀, hd₀, hQ₀]
    subst q

    ring

/-- For positive quartic order and monomial order greater than one, the Euler divisor is nonzero. -/
theorem rate_ne_zero_real {m p : ℝ} (hm : FieldInterpretation.real.lt 1 m)
    (hp : FieldInterpretation.real.lt 0 p) : m + 4*p + 1 ≠ 0 := by
  change 1 < m at hm
  change 0 < p at hp
  intro h
  linarith

/-- The real parts of the complex order tests give the same strict bound. -/
theorem rate_ne_zero_complex {m p : ℂ} (hm : 1 < m.re)
    (hp : 0 < p.re) : m + 4*p + 1 ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr
  linarith

end OSR.Toolkit.WeightedQuarticOrderLowering
