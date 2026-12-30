module

public import OSR.Toolkit.ReductionGivenDerivative
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.ConstantAffinePower
public import OSR.Toolkit.AffineQuadraticReciprocals

@[expose] public section

/-! # Raise a powered affine factor without a determinant

Integrate the first affine power and differentiate the remaining two powers
in place. Only integer shifts of existing bases occur. In particular, the
two affine polynomials may be proportional, and either of the other factors
may be stationary.
-/

namespace OSR.Toolkit.PoweredAffineIntegrationByParts
open OSR.Calculus OSR.FractionalPower
open AffineQuadraticReciprocals

abbrev firstAffine := line (v "d") (v "e")
abbrev secondAffine := line (v "f") (v "g")
abbrev quadratic := quad (v "b")
abbrev x := v "x"
abbrev m := v "m"
abbrev n := v "n"
abbrev p := v "p"
abbrev firstPower := Expr.pow firstAffine m
abbrev secondPower := Expr.pow secondAffine n
abbrev quadraticPower := Expr.pow quadratic p
abbrev shiftedD := Expr.pow firstAffine (add m (i 1))
abbrev shiftedE := Expr.pow secondAffine (add n (i (-1)))
abbrev shiftedQ := Expr.pow quadratic (add p (i (-1)))
abbrev qPrime := add (v "b") (mul (mul (i 2) (v "c")) x)
abbrev divisor := mul (v "e") (add m (i 1))
abbrev regularTests := [Condition.ne divisor (i 0)]
abbrev source := mul (mul firstPower secondPower) quadraticPower
abbrev term := mul (inv divisor) (mul (mul shiftedD secondPower) quadraticPower)
abbrev remainder := mul (mul (i (-1)) (mul (inv divisor) shiftedD))
  (add (mul (mul (mul n (v "g")) shiftedE) quadraticPower) (mul secondPower (mul (mul p qPrime) shiftedQ)))
abbrev regularResult := add term (mul (i 1) (v "I1"))
abbrev regularIntegrals := [("I1", remainder)]

local macro "read_parts" l:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [regularTests, source, term, remainder, divisor, shiftedD, shiftedE, shiftedQ,
    firstPower, secondPower, quadraticPower, firstAffine, secondAffine, quadratic, quad, line, AffineQuadraticReciprocals.sq, qPrime, x, m, n, p, v, i, inv, mul, add,
    TermIsDefined, exprValue, Expr.closed, Function.update, AllConditionsHold, ConditionHolds] $l)

/-- The three powered factors retain their original branches. -/
theorem moving {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" regularTests source regularResult regularIntegrals := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t ht => ?_
  read_parts at hc ht
  let d (u : K) := env "d" + env "e"*u
  let e (u : K) := env "f" + env "g"*u
  let q (u : K) := env "a" + env "b"*u + env "c"*u^2
  let k := (env "e" * (env "m"+1))⁻¹
  obtain ⟨⟨hD, hE⟩, hQ⟩ : (P.powDefined (d t) (env "m") ∧ P.powDefined (e t) (env "n")) ∧
      P.powDefined (q t) (env "p") := ht
  let L' := L.pow
  have hD' := hasDerivAt_pow_add_one L' hD (hasDerivAt_line (env "d") (env "e") t)
  have hE' := L'.hasDerivAt_comp_div hE (hasDerivAt_line (env "f") (env "g") t)
  have hQ' := L'.hasDerivAt_comp_div hQ (hasDerivAt_trinomial (env "a") (env "b") (env "c") t)
  have hA := ((hD'.fun_mul hE').fun_mul hQ').const_mul k
  have hEs := L'.defined_of_eq_add_int (-1) hE (q := env "n" + -1) (by push_cast; rfl)
  have hQs := L'.defined_of_eq_add_int (-1) hQ (q := env "p" + -1) (by push_cast; rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simpa [term, divisor, shiftedD, secondPower, quadraticPower, firstAffine, secondAffine, quadratic, quad, line, AffineQuadraticReciprocals.sq,
      m, n, p, v, i, inv, add, mul, exprValue, Expr.closed, Function.update, k] using hA
  · simpa [i, exprValue] using hasDerivAt_const t (1 : K)
  · read_parts at ⊢
    exact ⟨⟨hc, ⟨⟨L'.defined_add_one hD, hE⟩, hQ⟩⟩,
      ⟨⟨hc, L'.defined_add_one hD⟩, ⟨⟨hEs, hQ⟩, hE, hQs⟩⟩⟩
  · read_parts at ⊢
    have he := L'.pow_add_neg_one (env "n") (L'.ne_zero _ _ hE)
    have hq := L'.pow_add_neg_one (env "p") (L'.ne_zero _ _ hQ)
    dsimp [e] at he
    dsimp [q] at hq
    rw [he, hq]
    dsimp [d, e, q]
    simp only [div_eq_mul_inv]
    field_simp [hc.1, hc.2, L'.ne_zero _ _ hE, L'.ne_zero _ _ hQ]
    ring

abbrev stationaryTests := [Condition.eq (v "e") (i 0)]
abbrev stationaryResult := mul (.pow (v "d") m) (v "I1")
abbrev stationaryIntegrals := [("I1", mul secondPower quadraticPower)]

/-- A stationary first factor can be removed without changing its power. -/
theorem stationary {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" stationaryTests source stationaryResult stationaryIntegrals := by
  exact L.reduction_holds_pull_constant_affine_power_from_product
    (fun env u => by simp [m, v, TermIsDefined])
    (fun env u => by simp [m, v, exprValue]) (by decide)

end OSR.Toolkit.PoweredAffineIntegrationByParts
