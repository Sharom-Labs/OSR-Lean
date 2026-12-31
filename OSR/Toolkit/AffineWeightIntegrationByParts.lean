module

public import OSR.Toolkit.CenteredQuadraticPrimitive
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section

/-! # Integrating an affine weight before shifting the other powers

A plain affine weight may vanish: integrate it as the polynomial `B²/(2g)`
without requiring a principal-power value at `B=0`. The other two factors
are differentiated at their original bases. No quadratic discriminant or
resultant enters the calculation.
-/

namespace OSR.Toolkit.AffineWeightIntegrationByParts

open OSR.Calculus OSR.FractionalPower
open OSR.Toolkit.CenteredPowerPrimitive (v z add mul x affine quad m p)

abbrev weight := add (v "f") (mul (v "g") x)
abbrev inv (a : Expr) := Expr.pow a (z (-1))
abbrev halfSlopeInv := inv (mul (z 2) (v "g"))
-- A polynomial square, including when the weight is zero.
abbrev integratedWeight := mul halfSlopeInv (mul weight weight)
abbrev affPower := Expr.pow affine m
abbrev quadPower := Expr.pow quad p
abbrev source := mul (mul affPower weight) quadPower
abbrev tests : List Condition := [.ne (v "g") (z 0)]
abbrev qPrime := add (v "b") (mul (mul (z 2) (v "c")) x)
abbrev affSlope := mul (mul m (v "e")) (.pow affine (add m (z (-1))))
abbrev quadSlope := mul (mul p qPrime) (.pow quad (add p (z (-1))))
abbrev part := mul (mul affPower integratedWeight) quadPower
abbrev rest := mul (mul (z (-1)) integratedWeight)
  (add (mul affSlope quadPower) (mul affPower quadSlope))
abbrev result := add part (mul (z 1) (v "I1"))
abbrev integrals := [("I1", rest)]

local macro "read_weight" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [tests, source, part, rest, integratedWeight, halfSlopeInv, inv, weight,
    affPower, quadPower, affSlope, quadSlope, qPrime, affine, quad, m, p, x, v, z, add, mul,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, Function.update] $loc)

/-- Integrating the plain affine factor does not need the factor to be nonzero. -/
theorem plain {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" tests source result integrals := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t ht => ?_
  read_weight at hc ht
  let A (u : K) := env "d" + env "e"*u
  let B (u : K) := env "f" + env "g"*u
  let Q (u : K) := env "a" + env "b"*u + env "c"*u^2
  let scale := (2*env "g")⁻¹
  obtain ⟨hA, hQ⟩ : P.powDefined (A t) (env "m") ∧ P.powDefined (Q t) (env "p") := ht
  have dA := L.pow.hasDerivAt_comp_div hA (hasDerivAt_line (env "d") (env "e") t)
  have dQ := L.pow.hasDerivAt_comp_div hQ (hasDerivAt_trinomial (env "a") (env "b") (env "c") t)
  have dB : HasDerivAt B (env "g") t := hasDerivAt_line (env "f") (env "g") t
  have dW : HasDerivAt (fun u => scale * (B u * B u)) (B t) t := by
    refine ((dB.mul dB).const_mul scale).congr_deriv ?_
    dsimp [scale]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simpa [part, affPower, quadPower, integratedWeight, halfSlopeInv, inv, weight, affine, quad,
      x, m, p, v, z, mul, add, exprValue, Expr.closed, Function.update, A, B, Q, scale] using
      (dA.fun_mul dW).fun_mul dQ
  · simpa [z, exprValue] using hasDerivAt_const t (1 : K)
  · read_weight at ⊢
    exact ⟨⟨⟨hA, hc⟩, hQ⟩, hc, ⟨L.pow.defined_add_neg_one hA, hQ⟩, hA,
      L.pow.defined_add_neg_one hQ⟩
  · read_weight at ⊢
    have ha := L.pow.pow_add_neg_one (env "m") (L.pow.ne_zero _ _ hA)
    have hq := L.pow.pow_add_neg_one (env "p") (L.pow.ne_zero _ _ hQ)
    dsimp [A] at ha
    dsimp [Q] at hq
    rw [ha, hq]
    simp only [div_eq_mul_inv]
    ring

/-- With a powered second factor, integrate it at the same base. -/
abbrev poweredWeight := Expr.pow weight (v "n")
abbrev weightDivisor := mul (v "g") (add (v "n") (z 1))
abbrev poweredTests : List Condition := [.ne weightDivisor (z 0)]
abbrev raisedWeight := mul (inv weightDivisor) (.pow weight (add (v "n") (z 1)))
abbrev affInverse := inv affine
abbrev poweredSource := mul (mul poweredWeight quadPower) affInverse
abbrev poweredPart := mul (mul raisedWeight quadPower) affInverse
abbrev poweredRest := mul (mul (z (-1)) raisedWeight)
  (add (mul quadSlope affInverse) (mul quadPower (mul (mul (z (-1)) (v "e")) (.pow affine (z (-2))))))
abbrev poweredResult := add poweredPart (mul (z 1) (v "I1"))
abbrev poweredIntegrals := [("I1", poweredRest)]

local macro "read_power_weight" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [poweredTests, poweredSource, poweredPart, poweredRest, raisedWeight, weightDivisor,
    poweredWeight, affInverse, inv, weight, quadPower, quadSlope, qPrime, affine, quad, p, x, v, z,
    add, mul, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, Function.update] $loc)

/-- The quotient’s affine denominator and quadratic power keep their original bases. -/
theorem powered_over_affine {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" poweredTests poweredSource poweredResult poweredIntegrals := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t ht => ?_
  read_power_weight at hc ht
  let A (u : K) := env "d" + env "e"*u
  let B (u : K) := env "f" + env "g"*u
  let Q (u : K) := env "a" + env "b"*u + env "c"*u^2
  let k := (env "g" * (env "n" + 1))⁻¹
  obtain ⟨⟨hB, hQ⟩, hA₀⟩ : (P.powDefined (B t) (env "n") ∧ P.powDefined (Q t) (env "p")) ∧
      A t ≠ 0 := ht
  have dA := (hasDerivAt_line (env "d") (env "e") t).inv hA₀
  have dQ := L.pow.hasDerivAt_comp_div hQ (hasDerivAt_trinomial (env "a") (env "b") (env "c") t)
  have dB := hasDerivAt_pow_add_one L.pow hB (hasDerivAt_line (env "f") (env "g") t)
  have dW : HasDerivAt (fun u => k * P.pow (B u) (env "n" + 1)) (P.pow (B t) (env "n")) t := by
    refine (dB.const_mul k).congr_deriv ?_
    dsimp [k]
    field_simp [hc.1, hc.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simpa [poweredPart, affInverse, raisedWeight, weightDivisor, inv, weight, affine, quad, quadPower,
      x, p, v, z, mul, add, exprValue, Expr.closed, Function.update, A, B, Q, k] using
      (dW.fun_mul dQ).fun_mul dA
  · simpa [z, exprValue] using hasDerivAt_const t (1 : K)
  · read_power_weight at ⊢
    have hW := L.pow.defined_add_one hB
    exact ⟨⟨⟨⟨hc, hW⟩, hQ⟩, hA₀⟩, ⟨hc, hW⟩, ⟨L.pow.defined_add_neg_one hQ, hA₀⟩, hQ, hA₀⟩
  · read_power_weight at ⊢
    have hq := L.pow.pow_add_neg_one (env "p") (L.pow.ne_zero _ _ hQ)
    dsimp [Q] at hq
    rw [hq]
    simp only [div_eq_mul_inv]
    ring

end OSR.Toolkit.AffineWeightIntegrationByParts
