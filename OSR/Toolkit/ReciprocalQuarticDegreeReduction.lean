module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# Reciprocal quartic reductions by the actual leading term

For `Q = a + b*x² + c*x⁴`, write `Q = d*x^k + R` with the actual leading
term. Then `x^m/Q = (x^(m-k) − x^(m-k)*R/Q)/d`. The weight retaining the
original denominator has strictly lower monomial orders than the
source weight. No square root or order divisor is needed.
-/

namespace OSR.Toolkit.ReciprocalQuarticDegreeReduction

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev m := v "m"
abbrev x2 := Expr.pow x (z 2)
abbrev x4 := Expr.pow x (z 4)
abbrev quadratic := add a (mul b x2)
abbrev quartic := add quadratic (mul c x4)
abbrev inverse := Expr.pow quartic (z (-1))
abbrev source := mul (.pow x m) inverse

abbrev leading (isQuartic : Bool) := if isQuartic then c else b
abbrev tests (isQuartic : Bool) : List OSR.Condition :=
  if isQuartic then [.ne c (z 0)] else [.eq c (z 0), .ne b (z 0)]
abbrev remainder (isQuartic : Bool) := if isQuartic then quadratic else a
abbrev shift (isQuartic : Bool) := Expr.pow x (add m (z (if isQuartic then -4 else -2)))
abbrev result (isQuartic : Bool) :=
  mul (.pow (leading isQuartic) (z (-1))) (add (v "I1") (mul (z (-1)) (v "I2")))
abbrev integrals (isQuartic : Bool) := [("I1", shift isQuartic),
  ("I2", mul (mul (shift isQuartic) (remainder isQuartic)) inverse)]

local macro "read_degree" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [tests, source, inverse, result, integrals, leading, remainder, shift, quartic,
    quadratic, x2, x4, a, b, c, x, m, v, z, add, mul, AllConditionsHold, ConditionHolds,
    TermIsDefined, AllIntegrandsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update] $loc)

/-- Both charts retain the source power and reciprocal; only the weights in the result are changed. -/
theorem lower {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) (isQuartic : Bool) :
    ReductionHoldsForAllExponents I P "x" (tests isQuartic) source (result isQuartic) (integrals isQuartic) := by
  cases isQuartic
  · refine L.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
    read_degree at hc ht ⊢
    obtain ⟨hc, hb⟩ := hc
    obtain ⟨hX, hQ⟩ := ht
    simp only [hc, zero_mul, add_zero] at hQ ⊢
    have hS : P.powDefined t (env "m" + (-2)) := by
      simpa using L.pow.defined_add_int (-2) hX

    refine ⟨⟨hS, hQ⟩, hb, ?_⟩
    have he := L.pow.pow_eq_pow_mul_of_eq_add_nat (L.pow.ne_zero _ _ hX)
      (env "m") (env "m" + (-2)) 2 (by push_cast; ring)
    rw [he]
    generalize h : env "a" + env "b" * t ^ 2 = q at hQ ⊢
    field_simp [hQ, hb]
    subst q
    ring
  · refine L.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
    read_degree at hc ht ⊢
    obtain ⟨hX, hQ⟩ := ht
    have hS : P.powDefined t (env "m" + (-4)) := by
      simpa using L.pow.defined_add_int (-4) hX

    refine ⟨⟨hS, hQ⟩, hc, ?_⟩
    have he := L.pow.pow_eq_pow_mul_of_eq_add_nat (L.pow.ne_zero _ _ hX)
      (env "m") (env "m" + (-4)) 4 (by push_cast; ring)
    rw [he]
    generalize h : env "a" + env "b" * t ^ 2 + env "c" * t ^ 4 = q at hQ ⊢
    field_simp [hQ, hc]
    subst q
    ring

/-- The chart parameter identifies the monomial cancelled from the numerator.
The quartic chart retains `a + b*x²` as the remainder. The quadratic chart
retains only `a`, and its extra equality is used to remove `c*x⁴` in the
proof, not by changing the source expression. The two residual slots are
kept in the same order for both charts. -/
def chart (r : CalculusRule) (chartId : String) (isQuartic : Bool) : CalculusRule :=
  { r with
    id := chartId
    conditions := tests isQuartic
    result := result isQuartic
    integrals := integrals isQuartic }

end OSR.Toolkit.ReciprocalQuarticDegreeReduction
