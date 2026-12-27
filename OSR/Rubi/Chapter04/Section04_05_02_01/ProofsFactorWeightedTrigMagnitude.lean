module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules001To048
public import OSR.Toolkit.SeparatePowerMagnitude
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeightedScaleMagnitude

@[expose] public section

/-! # Factor the constant magnitude from the weighted sec power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

/-- Extract the scale's magnitude; keep the signed or complex phase of the original base. -/
def rubi04_05_02_01Rule047FactorWeightedTrigMagnitude : CalculusRule :=
  { rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting with
    id := "integration.rubi04_05_02_01Rule047FactorWeightedTrigMagnitude"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:46"
    result := mul (.pow (magnitude (v "c")) (v "n")) (v "I1")
    integrals := [("I1", mul (.pow (base "a" "b" (.app1 .sec (add (v "e") (mul (v "f") (v "x"))))) (v "m"))
      (normalized (v "c") (.pow (mul (v "d") (.app1 .sec (add (v "e") (mul (v "f") (v "x"))))) (v "p")) (v "n")))]
    offCutComplex := []
    conditions := [] }

theorem rubi04_05_02_01Rule047FactorWeightedTrigMagnitude_holds_real :
    rubi04_05_02_01Rule047FactorWeightedTrigMagnitude.HoldsForAllExponents .real :=
  weighted_scale_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real
    (.pow (base "a" "b" (.app1 .sec (add (v "e") (mul (v "f") (v "x"))))) (v "m")) (.pow (mul (v "d") (.app1 .sec (add (v "e") (mul (v "f") (v "x"))))) (v "p"))
    "c" "n" (by decide) (by decide) (by decide) (by decide)

example :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "b" then 0 else if k = "e" then 0
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_05_02_01Rule047FactorWeightedTrigMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_02_01Rule047FactorWeightedTrigMagnitude.body := by
  norm_num [rubi04_05_02_01Rule047FactorWeightedTrigMagnitude, rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec]

theorem rubi04_05_02_01Rule047FactorWeightedTrigMagnitude_holds_complex :
    rubi04_05_02_01Rule047FactorWeightedTrigMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  weighted_scale_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex
    (.pow (base "a" "b" (.app1 .sec (add (v "e") (mul (v "f") (v "x"))))) (v "m")) (.pow (mul (v "d") (.app1 .sec (add (v "e") (mul (v "f") (v "x"))))) (v "p"))
    "c" "n" (by decide) (by decide) (by decide) (by decide)

example :
    let env : String → ℂ := fun k => if k = "x" ∨ k = "b" then 0 else if k = "e" then ((0 : ℝ) : ℂ)
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_05_02_01Rule047FactorWeightedTrigMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_02_01Rule047FactorWeightedTrigMagnitude.body := by
  norm_num [rubi04_05_02_01Rule047FactorWeightedTrigMagnitude, rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec]

end OSR.Rubi
