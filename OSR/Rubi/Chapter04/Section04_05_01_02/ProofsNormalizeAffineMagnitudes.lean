module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules005To086
public import OSR.Toolkit.AffineMagnitudeReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Normalize an affine csc power by the sum of coefficient magnitudes -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

/-- Divide both coefficients by `|a| + |b|` and extract its power. -/
def rubi04_05_01_02Rule042NormalizeAffineMagnitude : CalculusRule :=
  { rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewriting with
    id := "integration.rubi04_05_01_02Rule042NormalizeAffineMagnitude"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:42"
    result := mul (.pow affineMagnitudeScale (v "m")) (v "I1")
    integrals := [("I1", mul (normalizedAffinePower (.app1 .csc (add (v "e") (mul (v "f") (v "x")))) (v "m")) (.pow (mul (v "d") (.app1 .csc (add (v "e") (mul (v "f") (v "x"))))) (v "n")))]
    conditions := [] }

theorem rubi04_05_01_02Rule042NormalizeAffineMagnitude_holds_real :
    rubi04_05_01_02Rule042NormalizeAffineMagnitude.HoldsForAllExponents .real :=
  weighted_affine_magnitude_reduction_holds InterpretationLaws.real AffineMagnitudeLaws.real
    (.app1 .csc (add (v "e") (mul (v "f") (v "x")))) (.pow (mul (v "d") (.app1 .csc (add (v "e") (mul (v "f") (v "x"))))) (v "n"))

example :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "a" then 0 else if k = "e" then Real.pi / 2
      else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_05_01_02Rule042NormalizeAffineMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_01_02Rule042NormalizeAffineMagnitude.body := by
  norm_num [rubi04_05_01_02Rule042NormalizeAffineMagnitude, rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.csc, ComplexFunctions.csc]

theorem rubi04_05_01_02Rule042NormalizeAffineMagnitude_holds_complex :
    rubi04_05_01_02Rule042NormalizeAffineMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  weighted_affine_magnitude_reduction_holds InterpretationLaws.complex AffineMagnitudeLaws.complex
    (.app1 .csc (add (v "e") (mul (v "f") (v "x")))) (.pow (mul (v "d") (.app1 .csc (add (v "e") (mul (v "f") (v "x"))))) (v "n"))

example :
    let env : String → ℂ := fun k => if k = "x" ∨ k = "a" then 0 else if k = "e" then (Real.pi : ℂ) / 2
      else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_05_01_02Rule042NormalizeAffineMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_01_02Rule042NormalizeAffineMagnitude.body := by
  norm_num [rubi04_05_01_02Rule042NormalizeAffineMagnitude, rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.csc, ComplexFunctions.csc]

end OSR.Rubi
