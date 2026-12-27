module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRule014
public import OSR.Toolkit.AffineMagnitudeReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Normalize an affine csc power by the sum of coefficient magnitudes -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

/-- Divide both coefficients by `|a| + |b|` and extract its power. -/
def rubi04_05_01_01Rule014NormalizeAffineMagnitude : CalculusRule :=
  { rubi04_05_01_01Rule014PowerOfLinearInCscRewriting with
    id := "integration.rubi04_05_01_01Rule014NormalizeAffineMagnitude"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:13"
    result := mul (.pow affineMagnitudeScale (v "n")) (v "I1")
    integrals := [("I1", normalizedAffinePower (.app1 .csc (add (v "c") (mul (v "d") (v "x")))) (v "n"))]
    conditions := [] }

theorem rubi04_05_01_01Rule014NormalizeAffineMagnitude_holds_real :
    rubi04_05_01_01Rule014NormalizeAffineMagnitude.HoldsForAllExponents .real :=
  affine_magnitude_reduction_holds InterpretationLaws.real AffineMagnitudeLaws.real
    (.app1 .csc (add (v "c") (mul (v "d") (v "x")))) "n" (by decide) (by decide)

example :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "a" then 0 else if k = "c" then Real.pi / 2
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_05_01_01Rule014NormalizeAffineMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_01_01Rule014NormalizeAffineMagnitude.body := by
  norm_num [rubi04_05_01_01Rule014NormalizeAffineMagnitude, rubi04_05_01_01Rule014PowerOfLinearInCscRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.csc, ComplexFunctions.csc]

theorem rubi04_05_01_01Rule014NormalizeAffineMagnitude_holds_complex :
    rubi04_05_01_01Rule014NormalizeAffineMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  affine_magnitude_reduction_holds InterpretationLaws.complex AffineMagnitudeLaws.complex
    (.app1 .csc (add (v "c") (mul (v "d") (v "x")))) "n" (by decide) (by decide)

example :
    let env : String → ℂ := fun k => if k = "x" ∨ k = "a" then 0 else if k = "c" then (Real.pi : ℂ) / 2
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_05_01_01Rule014NormalizeAffineMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_01_01Rule014NormalizeAffineMagnitude.body := by
  norm_num [rubi04_05_01_01Rule014NormalizeAffineMagnitude, rubi04_05_01_01Rule014PowerOfLinearInCscRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.csc, ComplexFunctions.csc]

end OSR.Rubi
