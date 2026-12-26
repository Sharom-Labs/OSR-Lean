module

public import OSR.Toolkit.LinearCombination

/-! # Raise a power of an inverse function in logarithmic integration by parts. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

/-- The primitive of the inverse-function factor divides by `n + 1`, not by `n`. -/
def inversePowerOrderCondition : Condition :=
  .ne (.app2 .add (.var "n") (.int 1)) (.int 0)

/-- The common denominator and the hypotheses that keep the logarithm's cut thin. -/
def logInverseOrderConditions : List Condition :=
  [inversePowerOrderCondition, .ne (.var "g") (.int 0), .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)]

/-- The product rule needs the raised power and the exponent obtained on differentiating it.
Both powers exist whenever the source power does, without an integrality or sign test. -/
theorem raised_inverse_power {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    {u n : K} (h : P.powDefined u n) :
    (P.powDefined u (n + 1) ∧ P.pow u (n + 1) = P.pow u n * u) ∧
      P.pow u (n + 1 + -1) = P.pow u n := by
  have hu := L.pow.ne_zero _ _ h
  exact ⟨⟨L.pow.defined_add_one h, L.pow.pow_add_one n hu⟩, by congr 1; ring⟩

/-- A point in the interior of the domain of each inverse function. -/
def logInverseSamplePoint (op : UnaryOperation) : ℝ := if op = .arccosh then 2 else 0

/-- Set `n = 0`, the other exponents and slopes to one, and choose the constant
of the inverse-function base so that the base equals one at the sample point. -/
def logInverseSampleEnv (op : UnaryOperation) (key : String) : ℝ :=
  if key = "n" then 0 else if key = "x" then logInverseSamplePoint op
  else if key = "a" then 1 - FieldInterpretation.real.fn op (logInverseSamplePoint op)
  else if key = "d2" ∨ (key = "e" ∧ op ≠ .arcsinh) then -1
  else if key = "f" then 2 else 1

/-- A real instance with the new exponent `n = 0` and the original source defined. -/
def LogInversePowerOrderExample (op : UnaryOperation) (r : CalculusRule) : Prop :=
  AllConditionsHold .real .real (logInverseSampleEnv op) r.conditions ∧
    TermIsDefined .real .real (logInverseSampleEnv op) r.body

end OSR.Toolkit
