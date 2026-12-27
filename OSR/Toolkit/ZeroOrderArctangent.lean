module

public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.ReciprocalCutInstances

@[expose] public section
noncomputable section

/-! # Zero-order inverse tangent factors and their test points -/

namespace OSR.Toolkit
open OSR.Calculus OSR.FractionalPower Filter Topology

/-- The exponent zero makes the factor constant, even at nonreal parameters. -/
theorem arctan_zero_order_pow (E : HeadInterpretation ℂ) (v c n : ℂ) (hn : n = 0) :
    c * (PowerExtension.complexWithHeads E).pow v n = c := by
  subst n
  simpa using congrArg (c * ·) ((InterpretationLaws.complexWithHeads E).pow.pow_int v 0)

/-- Set the angle to `1+i` in both formulas, and the base of the outer power to 1. -/
def zeroOrderArctanEnv (cot : Bool) (s : String) : ℂ :=
  if s = "n" then 0 else if s = "a" then 1 - ComplexFunctions.arctan (1 + Complex.I)
  else if s = "c" then if cot then (1 + Complex.I)⁻¹ else 1 + Complex.I else 1

/-- The new rule covers a source defined near `x=1` even though the old condition fails. -/
def ZeroOrderArctanInstance (r old : CalculusRule) (cot : Bool) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  let env := zeroOrderArctanEnv cot
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
  (∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers I P (Function.update env "x" x) r.body) ∧
  ¬ (∀ c ∈ old.conditions, ConditionHoldsWithPowers I P env c)

theorem zero_order_arctan_rad : (1 + Complex.I)^2 = 2 * Complex.I := by
  linear_combination Complex.I_sq

end OSR.Toolkit
