module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsForTwoAffineQuadraticOrderResonance
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Two affine weights in the coordinate of a degree-one power

The product of the weights is a polynomial of degree two in the affine
radicand. Each of its terms gives an unweighted residual whose order
is a nonnegative integer shift of the original order. This chart uses
neither a denominator in the exponent nor any new source cuts.

In particular, the formula does not split at the exponents where an
explicit primitive of an individual residual would require a logarithm.
The residuals retain the source coordinate and are checked at the same
points as the original expression.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace TwoAffineWeightsAtDegreeOne

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (B : Expr) := Expr.pow B (z (-1))
abbrev x := v "x"
abbrev q := add (v "a") (mul (v "b") x)
abbrev quadratic := add q (mul (v "c") (.pow x (z 2)))
abbrev p := v "p"
abbrev slope₁ := mul (v "e") (inv (v "b"))
abbrev slope₂ := mul (v "g") (inv (v "b"))
abbrev intercept₁ := add (v "d") (mul (mul (z (-1)) (v "a")) slope₁)
abbrev intercept₂ := add (v "f") (mul (mul (z (-1)) (v "a")) slope₂)
abbrev power₀ := Expr.pow q p
abbrev power₁ := Expr.pow q (add p (z 1))
abbrev power₂ := Expr.pow q (add p (z 2))

end TwoAffineWeightsAtDegreeOne

open TwoAffineWeightsAtDegreeOne

/-- Change the result only: the polynomial in the affine radicand shifts the residual orders. -/
def rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm.id ++ "AtDegreeOne"
    shape := .antiderivRec
    conditions := [.eq (v "c") (z 0), .ne (v "b") (z 0)]
    result := add (add (mul (mul intercept₁ intercept₂) (v "I1"))
      (mul (add (mul intercept₁ slope₂) (mul slope₁ intercept₂)) (v "I2"))) (mul (mul slope₁ slope₂) (v "I3"))
    integrals := [("I1", power₀), ("I2", power₁), ("I3", power₂)] }

private theorem affine_coordinates {K : Type} [Field K] (a b d e t : K) (hb : b ≠ 0) :
    d+e*t = (d-a*(e*b⁻¹)) + (e*b⁻¹)*(a+b*t) := by
  field_simp <;> ring

private theorem degree_one_holds {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
  let R := env "a" + env "b"*t
  let W := P.pow R (env "p")
  have hcs : env "c" = 0 ∧ env "b" ≠ 0 := by
    simpa [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne,
      v, z, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  obtain ⟨hc, hb⟩ := hcs
  have h : P.powDefined R (env "p") := by
    simpa [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne,
      rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm,
      TermIsDefined, exprValue, Expr.closed, Expr.varList, Function.update, hc, R] using ht
  have h₁ := L.shift 1 1 h (v := R) (e := env "p"+1) (r := W*R) rfl (by push_cast; ring) (by simp [W])
  have h₂ := L.shift 1 2 h (v := R) (e := env "p"+2) (r := W*R^2) rfl (by push_cast; ring) (by simp [W])
  have hvals : P.pow R (env "p"+1) = W*R ∧ P.pow R (env "p"+2) = W*R^2 := ⟨h₁.2, h₂.2⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne,
      AllIntegrandsDefined, TermIsDefined, exprValue, power₀, power₁, power₂, q, x, p, add, mul, v, z,
      Expr.closed, Expr.varList, Function.update, R] using And.intro h (And.intro h₁.1 h₂.1)
  · simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne,
      intercept₁, intercept₂, slope₁, slope₂, v, z, add, mul, inv, TermIsDefined, exprValue, assignmentWithIntegrals, hb]
  · have hd := affine_coordinates (env "a") (env "b") (env "d") (env "e") t hb
    have hf := affine_coordinates (env "a") (env "b") (env "f") (env "g") t hb
    dsimp only [R, W] at hvals
    simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne,
      rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm,
      intercept₁, intercept₂, slope₁, slope₂, power₀, power₁, power₂, v, z, x, p, q, add, mul, inv, assignmentWithIntegrals,
      exprValue, Function.update, hc, hvals.1, hvals.2]
    rw [hd, hf]
    ring

/-- There is no extra order condition on the degree-one chart. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne_holds_real :
    rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (degree_one_holds InterpretationLaws.real)

/-- Integer shifts of the same affine base preserve the complex branch. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne_holds_complex :
    rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (degree_one_holds InterpretationLaws.complex)

end OSR.Rubi
