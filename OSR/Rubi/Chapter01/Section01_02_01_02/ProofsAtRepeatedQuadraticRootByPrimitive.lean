module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.RepeatedRootQuadraticPrimitive
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Affine times quadratic powers at a repeated root

Use the quadratic primitive on the repeated-root chart and the constant
factor rule when the quadratic has dropped all the way to degree zero.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.RepeatedRootPrimitive

private theorem repeated_conditions {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (env : String → 𝕜)
    (h : AllConditionsHold I P env [.eq disc (z 0), .ne (divisor (v "p")) (z 0)]) :
    env "b" ^ 2 = 4 * env "a" * env "c" ∧ 2 * env "c" * (2 * env "p" + 1) ≠ 0 := by
  simp [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at h
  exact ⟨by linear_combination h.1, mul_ne_zero (mul_ne_zero (by norm_num) h.2.1) h.2.2⟩

/-- At a repeated root, integrate the quadratic power first. -/
def rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot : CalculusRule :=
  { rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot"
    result := add (boundary (v "m") (v "p")) (mul (weight (v "m") (v "p")) (v "I1"))
    integrals := [("I1", residual (v "m") (v "p"))]
    conditions := [.eq disc (z 0), .ne (divisor (v "p")) (z 0)] }

theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot_holds_real :
    rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot.HoldsForAllExponents .real :=
  power_product InterpretationLaws.real repeated_conditions

theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot_holds_complex :
    rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  power_product InterpretationLaws.complex repeated_conditions

/-- When the quadratic is constant, carry its power outside the integral. -/
def rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic : CalculusRule :=
  { rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic"
    result := mul (.pow (v "a") (v "p")) (v "I1")
    integrals := [("I1", .pow affine (v "m"))]
    conditions := [.eq (v "b") (z 0), .eq (v "c") (z 0)] }

theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic_holds_real :
    rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic.HoldsForAllExponents .real :=
  at_constant_quadratic InterpretationLaws.real

theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic_holds_complex :
    rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  at_constant_quadratic InterpretationLaws.complex

/-- At a repeated root, integrate the quadratic power first. -/
def rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot : CalculusRule :=
  { rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot"
    result := add (boundary (v "m") (v "p")) (mul (weight (v "m") (v "p")) (v "I1"))
    integrals := [("I1", residual (v "m") (v "p"))]
    conditions := [.eq disc (z 0), .ne (divisor (v "p")) (z 0)] }

theorem rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot_holds_real :
    rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot.HoldsForAllExponents .real :=
  power_product InterpretationLaws.real repeated_conditions

theorem rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot_holds_complex :
    rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  power_product InterpretationLaws.complex repeated_conditions

/-- When the quadratic is constant, carry its power outside the integral. -/
def rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic : CalculusRule :=
  { rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic"
    result := mul (.pow (v "a") (v "p")) (v "I1")
    integrals := [("I1", .pow affine (v "m"))]
    conditions := [.eq (v "b") (z 0), .eq (v "c") (z 0)] }

theorem rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic_holds_real :
    rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic.HoldsForAllExponents .real :=
  at_constant_quadratic InterpretationLaws.real

theorem rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic_holds_complex :
    rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  at_constant_quadratic InterpretationLaws.complex

/-- At a repeated root, integrate the quadratic power first. -/
def rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot : CalculusRule :=
  { rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot"
    result := add (boundary (v "m") (v "p")) (mul (weight (v "m") (v "p")) (v "I1"))
    integrals := [("I1", residual (v "m") (v "p"))]
    conditions := [.eq disc (z 0), .ne (divisor (v "p")) (z 0)] }

theorem rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot_holds_real :
    rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot.HoldsForAllExponents .real :=
  power_product InterpretationLaws.real repeated_conditions

theorem rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot_holds_complex :
    rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  power_product InterpretationLaws.complex repeated_conditions

/-- When the quadratic is constant, carry its power outside the integral. -/
def rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic : CalculusRule :=
  { rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic"
    result := mul (.pow (v "a") (v "p")) (v "I1")
    integrals := [("I1", .pow affine (v "m"))]
    conditions := [.eq (v "b") (z 0), .eq (v "c") (z 0)] }

theorem rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic_holds_real :
    rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic.HoldsForAllExponents .real :=
  at_constant_quadratic InterpretationLaws.real

theorem rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic_holds_complex :
    rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  at_constant_quadratic InterpretationLaws.complex

/-- At a repeated root, integrate the quadratic power first. -/
def rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot : CalculusRule :=
  { rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot"
    result := add (boundary (v "m") (v "p")) (mul (weight (v "m") (v "p")) (v "I1"))
    integrals := [("I1", residual (v "m") (v "p"))]
    conditions := [.eq disc (z 0), .ne (divisor (v "p")) (z 0)] }

theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot_holds_real :
    rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot.HoldsForAllExponents .real :=
  power_product InterpretationLaws.real repeated_conditions

theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot_holds_complex :
    rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  power_product InterpretationLaws.complex repeated_conditions

/-- When the quadratic is constant, carry its power outside the integral. -/
def rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic : CalculusRule :=
  { rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic"
    result := mul (.pow (v "a") (v "p")) (v "I1")
    integrals := [("I1", .pow affine (v "m"))]
    conditions := [.eq (v "b") (z 0), .eq (v "c") (z 0)] }

theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic_holds_real :
    rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic.HoldsForAllExponents .real :=
  at_constant_quadratic InterpretationLaws.real

theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic_holds_complex :
    rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  at_constant_quadratic InterpretationLaws.complex

end OSR.Rubi
