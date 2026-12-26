module

public import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Dropping zero-coefficient terms before manipulating powers -/

namespace OSR.Toolkit
open OSR.Calculus OSR.FractionalPower Filter Topology

/-- The test point has vanishing nonconstant terms in the first polynomial.
The optional switch makes the second quadratic constant in the test as well. -/
def zeroPolynomialCoefficientsEnv (quadraticPair : Bool) (s : String) : ℂ :=
  if s = "b" ∨ s = "c" ∨ (quadraticPair = true ∧ (s = "e" ∨ s = "f" ∨ s = "h")) then 0 else 1

/-- The specialised result applies near `x=1` although the old parameter test fails. -/
def ZeroPolynomialCoefficientsInstance (r old : CalculusRule) (quadraticPair : Bool) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  let env := zeroPolynomialCoefficientsEnv quadraticPair
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
  (∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers I P (Function.update env "x" x) r.body) ∧
  ¬ (∀ c ∈ old.conditions, ConditionHoldsWithPowers I P env c)

end OSR.Toolkit
