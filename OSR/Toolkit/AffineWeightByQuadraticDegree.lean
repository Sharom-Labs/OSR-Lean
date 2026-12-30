module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Two affine weights over a polynomial power, by degree

When the radicand is affine, both weights are affine in the radicand itself.
Expanding their product gives nonnegative shifts of the same power. This
uses the original base at each point and never splits a fractional power.
-/

namespace OSR.Toolkit.AffineWeightByQuadraticDegree
open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (B : Expr) := Expr.pow B (z (-1))
abbrev x := v "x"
abbrev q := add (v "a") (mul (v "b") x)
abbrev quadraticBase := add q (mul (v "c") (.pow x (z 2)))
abbrev p := v "p"
abbrev firstSlope := mul (v "e") (inv (v "b"))
abbrev secondSlope := mul (v "g") (inv (v "b"))
abbrev firstIntercept := add (v "d") (mul (mul (z (-1)) (v "a")) firstSlope)
abbrev secondIntercept := add (v "f") (mul (mul (z (-1)) (v "a")) secondSlope)
abbrev originalPower := Expr.pow q p
abbrev raisedOnce := Expr.pow q (add p (z 1))
abbrev raisedTwice := Expr.pow q (add p (z 2))

abbrev firstWeight := add (v "d") (mul (v "e") x)
abbrev secondWeight := add (v "f") (mul (v "g") x)
abbrev source := mul (mul firstWeight secondWeight) (.pow quadraticBase p)
abbrev linearTests := [Condition.eq (v "c") (z 0), .ne (v "b") (z 0)]
abbrev linearResult := add (add (mul (mul firstIntercept secondIntercept) (v "I1"))
      (mul (add (mul firstIntercept secondSlope) (mul firstSlope secondIntercept)) (v "I2"))) (mul (mul firstSlope secondSlope) (v "I3"))
abbrev linearIntegrals := [("I1", originalPower), ("I2", raisedOnce), ("I3", raisedTwice)]

private theorem affine_coordinates {K : Type} [Field K] (a b d e t : K) (hb : b ≠ 0) :
    d+e*t = (d-a*(e*b⁻¹)) + (e*b⁻¹)*(a+b*t) := by
  field_simp <;> ring

theorem degree_one {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" linearTests source linearResult linearIntegrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
  let R := env "a" + env "b"*t
  let W := P.pow R (env "p")
  have hcs : env "c" = 0 ∧ env "b" ≠ 0 := by
    simpa [linearTests,
      v, z, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  obtain ⟨hc, hb⟩ := hcs
  have h : P.powDefined R (env "p") := by
    simpa [source, firstWeight, secondWeight, mul, add, quadraticBase, q, p, x, v, z,
      TermIsDefined, exprValue, Expr.closed, Expr.varList, Function.update, hc, R] using ht
  have h₁ := L.shift 1 1 h (v := R) (e := env "p"+1) (r := W*R) rfl (by push_cast; ring) (by simp [W])
  have h₂ := L.shift 1 2 h (v := R) (e := env "p"+2) (r := W*R^2) rfl (by push_cast; ring) (by simp [W])
  have hvals : P.pow R (env "p"+1) = W*R ∧ P.pow R (env "p"+2) = W*R^2 := ⟨h₁.2, h₂.2⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [linearIntegrals,
      AllIntegrandsDefined, TermIsDefined, exprValue, originalPower, raisedOnce, raisedTwice, q, x, p, add, mul, v, z,
      Expr.closed, Expr.varList, Function.update, R] using And.intro h (And.intro h₁.1 h₂.1)
  · simp [linearResult, linearIntegrals,
      firstIntercept, secondIntercept, firstSlope, secondSlope, v, z, add, mul, inv, TermIsDefined, exprValue, assignmentWithIntegrals, hb]
  · have hd := affine_coordinates (env "a") (env "b") (env "d") (env "e") t hb
    have hf := affine_coordinates (env "a") (env "b") (env "f") (env "g") t hb
    dsimp only [R, W] at hvals
    simp [source, firstWeight, secondWeight, quadraticBase, linearResult, linearIntegrals,
      firstIntercept, secondIntercept, firstSlope, secondSlope, originalPower, raisedOnce, raisedTwice, v, z, x, p, q, add, mul, inv, assignmentWithIntegrals,
      exprValue, Function.update, hc, hvals.1, hvals.2]
    rw [hd, hf]
    ring

/-- Divide the product of the weights by the quadratic radicand. The
remainder has degree at most one, so only unweighted powers and a singly
weighted power remain; the highest order is raised at the original base. -/
abbrev quadraticScale := mul (mul (v "e") (v "g")) (inv (v "c"))
abbrev remainderConstant := add (mul (v "d") (v "f")) (mul (z (-1)) (mul quadraticScale (v "a")))
abbrev remainderLinear := add (add (mul (v "e") (v "f")) (mul (v "d") (v "g")))
  (mul (z (-1)) (mul quadraticScale (v "b")))
abbrev quadraticTests := [Condition.ne (v "c") (z 0)]
abbrev quadraticResult := add (add (mul quadraticScale (v "I1")) (mul remainderConstant (v "I2")))
  (mul remainderLinear (v "I3"))
abbrev quadraticIntegrals := [("I1", Expr.pow quadraticBase (add p (z 1))), ("I2", Expr.pow quadraticBase p),
  ("I3", mul x (Expr.pow quadraticBase p))]

private theorem divide_weight {K : Type} [Field K] (a b c d e f g t : K) (hc : c ≠ 0) :
    (d+e*t)*(f+g*t) = (e*g*c⁻¹)*(a+b*t+c*t^2) + (d*f-(e*g*c⁻¹)*a) +
      (e*f+d*g-(e*g*c⁻¹)*b)*t := by
  field_simp [hc]
  ring

local macro "read_affine_weights" l:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [source, firstWeight, secondWeight, quadraticScale, remainderConstant, remainderLinear,
    quadraticResult, quadraticIntegrals, quadraticBase, q, x, p, v, z, add, mul, inv, AllIntegrandsDefined,
    TermIsDefined, exprValue, Expr.closed, Function.update, assignmentWithIntegrals] $l)

/-- There is no discriminant or exponent divisor in the degree-two chart. -/
theorem degree_two {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" quadraticTests source quadraticResult quadraticIntegrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
  have hn : env "c" ≠ 0 := by
    simpa [quadraticTests, v, z, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  read_affine_weights at ht
  let qt := env "a"+env "b"*t+env "c"*t^2
  have h : P.powDefined qt (env "p") := ht
  have hs := L.shift 1 1 h (e := env "p"+1) (r := P.pow qt (env "p") * qt)
    rfl (by push_cast; ring) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · read_affine_weights at ⊢
    exact ⟨hs.1, h⟩
  · read_affine_weights at ⊢
    exact hn
  · read_affine_weights at ⊢
    dsimp [qt] at hs
    rw [hs.2]
    have hd := divide_weight (env "a") (env "b") (env "c") (env "d") (env "e") (env "f") (env "g") t hn
    rw [hd]
    ring

abbrev constantTests := [Condition.eq (v "c") (z 0), .eq (v "b") (z 0)]
abbrev constantResult := mul (Expr.pow (v "a") p) (v "I1")
abbrev constantIntegrals := [("I1", mul firstWeight secondWeight)]

/-- A constant radicand can be pulled out as its existing power value. -/
theorem degree_zero {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" constantTests source constantResult constantIntegrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
  have ⟨hc, hb⟩ : env "c" = 0 ∧ env "b" = 0 := by
    simpa [constantTests, v, z, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  read_affine_weights at ht
  have h : P.powDefined (env "a") (env "p") := by simpa [hc, hb] using ht
  refine ⟨by simp [constantIntegrals, firstWeight, secondWeight, TermIsDefined, AllIntegrandsDefined, mul, add, v, x], ?_, ?_⟩
  · simpa [constantResult, p, v, mul, TermIsDefined, Expr.closed, exprValue,
      assignmentWithIntegrals] using h
  · simp [source, constantResult, constantIntegrals, firstWeight, secondWeight, quadraticBase, q, x, p, v, z,
      add, mul, exprValue, Function.update, assignmentWithIntegrals, hb, hc, mul_left_comm, mul_comm, mul_assoc]

end OSR.Toolkit.AffineWeightByQuadraticDegree
