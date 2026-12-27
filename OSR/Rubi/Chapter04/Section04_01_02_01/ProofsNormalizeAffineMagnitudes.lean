module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules024To099
public import OSR.Toolkit.AffineMagnitudeReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Normalize an affine sin power by the sum of coefficient magnitudes -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

/-- Divide both coefficients by `|a| + |b|` and extract its power. -/
def rubi04_01_02_01Rule054NormalizeAffineMagnitude : CalculusRule :=
  { rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting with
    id := "integration.rubi04_01_02_01Rule054NormalizeAffineMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:54"
    result := mul (.pow affineMagnitudeScale (v "m")) (v "I1")
    integrals := [("I1", mul (normalizedAffinePower (.app1 .sin (add (v "e") (mul (v "f") (v "x")))) (v "m")) (.pow (mul (v "d") (.app1 .sin (add (v "e") (mul (v "f") (v "x"))))) (v "n")))]
    conditions := [] }

theorem rubi04_01_02_01Rule054NormalizeAffineMagnitude_holds_real :
    rubi04_01_02_01Rule054NormalizeAffineMagnitude.HoldsForAllExponents .real :=
  weighted_affine_magnitude_reduction_holds InterpretationLaws.real AffineMagnitudeLaws.real
    (.app1 .sin (add (v "e") (mul (v "f") (v "x")))) (.pow (mul (v "d") (.app1 .sin (add (v "e") (mul (v "f") (v "x"))))) (v "n"))

example :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "a" then 0 else if k = "e" then Real.pi / 2
      else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_01_02_01Rule054NormalizeAffineMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_02_01Rule054NormalizeAffineMagnitude.body := by
  norm_num [rubi04_01_02_01Rule054NormalizeAffineMagnitude, rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.csc, ComplexFunctions.csc]

theorem rubi04_01_02_01Rule054NormalizeAffineMagnitude_holds_complex :
    rubi04_01_02_01Rule054NormalizeAffineMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  weighted_affine_magnitude_reduction_holds InterpretationLaws.complex AffineMagnitudeLaws.complex
    (.app1 .sin (add (v "e") (mul (v "f") (v "x")))) (.pow (mul (v "d") (.app1 .sin (add (v "e") (mul (v "f") (v "x"))))) (v "n"))

example :
    let env : String → ℂ := fun k => if k = "x" ∨ k = "a" then 0 else if k = "e" then (Real.pi : ℂ) / 2
      else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_01_02_01Rule054NormalizeAffineMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_02_01Rule054NormalizeAffineMagnitude.body := by
  norm_num [rubi04_01_02_01Rule054NormalizeAffineMagnitude, rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.csc, ComplexFunctions.csc]

end OSR.Rubi
