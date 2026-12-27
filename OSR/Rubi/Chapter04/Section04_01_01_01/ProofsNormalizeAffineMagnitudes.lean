module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules014To022
public import OSR.Toolkit.AffineMagnitudeReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Normalize an affine sin power by the sum of coefficient magnitudes -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

/-- Divide both coefficients by `|a| + |b|` and extract its power. -/
def rubi04_01_01_01Rule022NormalizeAffineMagnitude : CalculusRule :=
  { rubi04_01_01_01Rule022PowerOfLinearInSinRewriting with
    id := "integration.rubi04_01_01_01Rule022NormalizeAffineMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:19"
    result := mul (.pow affineMagnitudeScale (v "n")) (v "I1")
    integrals := [("I1", normalizedAffinePower (.app1 .sin (add (v "c") (mul (v "d") (v "x")))) (v "n"))]
    conditions := [] }

theorem rubi04_01_01_01Rule022NormalizeAffineMagnitude_holds_real :
    rubi04_01_01_01Rule022NormalizeAffineMagnitude.HoldsForAllExponents .real :=
  affine_magnitude_reduction_holds InterpretationLaws.real AffineMagnitudeLaws.real
    (.app1 .sin (add (v "c") (mul (v "d") (v "x")))) "n" (by decide) (by decide)

example :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "a" then 0 else if k = "c" then Real.pi / 2
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_01_01_01Rule022NormalizeAffineMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_01_01Rule022NormalizeAffineMagnitude.body := by
  norm_num [rubi04_01_01_01Rule022NormalizeAffineMagnitude, rubi04_01_01_01Rule022PowerOfLinearInSinRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.csc, ComplexFunctions.csc]

theorem rubi04_01_01_01Rule022NormalizeAffineMagnitude_holds_complex :
    rubi04_01_01_01Rule022NormalizeAffineMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  affine_magnitude_reduction_holds InterpretationLaws.complex AffineMagnitudeLaws.complex
    (.app1 .sin (add (v "c") (mul (v "d") (v "x")))) "n" (by decide) (by decide)

example :
    let env : String → ℂ := fun k => if k = "x" ∨ k = "a" then 0 else if k = "c" then (Real.pi : ℂ) / 2
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_01_01_01Rule022NormalizeAffineMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_01_01Rule022NormalizeAffineMagnitude.body := by
  norm_num [rubi04_01_01_01Rule022NormalizeAffineMagnitude, rubi04_01_01_01Rule022PowerOfLinearInSinRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.csc, ComplexFunctions.csc]

end OSR.Rubi
