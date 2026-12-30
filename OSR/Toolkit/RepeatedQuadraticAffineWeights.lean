module

public import OSR.Toolkit.RepeatedQuadraticOrderShift

@[expose] public section

/-! # Repeated quadratic order shifts with affine weights

The shift is independent of the weight. A single affine numerator, a product
of two affine factors, and an affine power times an affine numerator differ
only in the weight and its first derivative.

The leading coefficient, discriminant and exponent decide whether the
common shift can be used. The affine factors are not required to have
nonzero slopes. In particular, the same derivative applies when either
factor is constant. The powered affine factor follows the existing
power domain; its exponent is not split or replaced.
-/

namespace OSR.Toolkit.RepeatedQuadraticAffineWeights

open OSR.Calculus OSR.FractionalPower OSR.Toolkit
open OSR.Toolkit.CenteredPowerPrimitive (v z add mul x quad p c)
open OSR.Toolkit.AffineQuadraticResonance (quadraticValue)
open OSR.Toolkit.RepeatedQuadraticOrderShift (shiftedResult shiftedResidual weighted_reduction)

/-- The three affine weights that occur in the raising recurrences. -/
inductive WeightKind where
  | affine
  | product
  | poweredProduct

abbrev affine := add (v "d") (mul (v "e") x)
abbrev second := add (v "f") (mul (v "g") x)
abbrev affinePower := Expr.pow affine (v "m")
abbrev affinePowerSlope := mul (mul (v "m") (.pow affine (add (v "m") (z (-1))))) (v "e")

def weight : WeightKind → Expr
  | .affine => affine
  | .product => mul affine second
  | .poweredProduct => mul affinePower second

def weightSlope : WeightKind → Expr
  | .affine => v "e"
  | .product => add (mul (v "e") second) (mul affine (v "g"))
  | .poweredProduct => add (mul affinePowerSlope second) (mul affinePower (v "g"))

abbrev source (k : WeightKind) := mul (weight k) (.pow quad p)

/-- The quadratic rather than the weight determines the chart. -/
abbrev repeated : Condition := .eq OSR.Toolkit.AffineQuadraticResonance.discriminant (z 0)
abbrev genuine : Condition := .ne c (z 0)
/-- Exclude the logarithmic order, not an affine intercept or slope. -/
abbrev rateNonzero : Condition := .ne OSR.Toolkit.RepeatedQuadraticOrderShift.rate (z 0)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Both affine derivatives are computed before lifting the common quadratic shift. -/
theorem affine_weighted_reduction (L : InterpretationLaws I P) (k : WeightKind) :
    ReductionHoldsForAllExponents I P "x" [repeated, genuine, rateNonzero] (source k)
      (shiftedResult (weight k)) [("I1", shiftedResidual (weightSlope k))] := by
  refine weighted_reduction L (by cases k <;> decide) ?_ fun env _ t ht => ?_
  · intro env h
    obtain ⟨hr, hg, hn, _⟩ := h
    simp [repeated, genuine, rateNonzero, OSR.Toolkit.AffineQuadraticResonance.discriminant,
      OSR.Toolkit.RepeatedQuadraticOrderShift.rate, ConditionHolds, TermIsDefined, exprValue,
      Expr.closed, sub_eq_add_neg] at hr hg hn
    exact ⟨hg, by simpa only [sub_eq_add_neg] using hr, hn⟩
  have hp : P.powDefined (quadraticValue (env "a") (env "b") (env "c") t) (env "p") := by
    simpa [quadraticValue, exprValue, Function.update] using ht.2.2.2
  let A := fun u : 𝕜 => env "d" + env "e" * u
  let B := fun u : 𝕜 => env "f" + env "g" * u
  have dA : HasDerivAt A (env "e") t := by
    simpa [A] using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
  have dB : HasDerivAt B (env "g") t := by
    simpa [B] using ((hasDerivAt_id t).const_mul (env "g")).const_add (env "f")
  refine ⟨ht.1, ?_, hp, ?_, ?_⟩
  · cases k with
    | affine => trivial
    | product => trivial
    | poweredProduct =>
      have ha : P.powDefined (A t) (env "m") := by
        simpa [A, exprValue, Function.update] using ht.1.1.2.2
      have ha' := L.pow.defined_add_neg_one ha
      have hs : TermIsDefined I P (Function.update env "x" t)
          (.pow affine (add (v "m") (z (-1)))) := by
        simpa [A, TermIsDefined, Expr.closed, exprValue, Function.update] using ha'
      exact ⟨⟨⟨⟨trivial, hs⟩, trivial⟩, ht.1.2⟩, ⟨ht.1.1, trivial⟩⟩
  · simp [source, quadraticValue, exprValue, Function.update]
  · cases k with
    | affine => simpa [weight, weightSlope, exprValue, Function.update, A] using dA
    | product => simpa [weight, weightSlope, exprValue, Function.update, A, B] using dA.fun_mul dB
    | poweredProduct =>
      have ha : P.powDefined (A t) (env "m") := by
        simpa [A, exprValue, Function.update] using ht.1.1.2.2
      have da := L.pow.hasDerivAt_comp ha dA
      simpa [weight, weightSlope, exprValue, Function.update, A, B, sub_eq_add_neg] using da.fun_mul dB

end OSR.Toolkit.RepeatedQuadraticAffineWeights
