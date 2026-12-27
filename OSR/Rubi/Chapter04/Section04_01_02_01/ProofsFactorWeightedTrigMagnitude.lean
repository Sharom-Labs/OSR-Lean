module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules024To099
public import OSR.Toolkit.SeparatePowerMagnitude
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeightedScaleMagnitude

@[expose] public section

/-! # Factor the constant magnitude from the weighted sin power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

/-- Extract the scale's magnitude; keep the signed or complex phase of the original base. -/
def rubi04_01_02_01Rule053FactorWeightedTrigMagnitude : CalculusRule :=
  { rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewriting with
    id := "integration.rubi04_01_02_01Rule053FactorWeightedTrigMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:53"
    result := mul (.pow (magnitude (v "d")) (v "n")) (v "I1")
    integrals := [("I1", mul (.pow (base "a" "b" (.app1 .sin (add (v "e") (mul (v "f") (v "x"))))) (v "m"))
      (normalized (v "d") (.app1 .sin (add (v "e") (mul (v "f") (v "x")))) (v "n")))]
    conditions := [] }

theorem rubi04_01_02_01Rule053FactorWeightedTrigMagnitude_holds_real :
    rubi04_01_02_01Rule053FactorWeightedTrigMagnitude.HoldsForAllExponents .real :=
  weighted_scale_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real
    (.pow (base "a" "b" (.app1 .sin (add (v "e") (mul (v "f") (v "x"))))) (v "m")) (.app1 .sin (add (v "e") (mul (v "f") (v "x"))))
    "d" "n" (by decide) (by decide) (by decide) (by decide)

example :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "b" then 0 else if k = "e" then Real.pi / 2
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_01_02_01Rule053FactorWeightedTrigMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_02_01Rule053FactorWeightedTrigMagnitude.body := by
  norm_num [rubi04_01_02_01Rule053FactorWeightedTrigMagnitude, rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec]

theorem rubi04_01_02_01Rule053FactorWeightedTrigMagnitude_holds_complex :
    rubi04_01_02_01Rule053FactorWeightedTrigMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  weighted_scale_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex
    (.pow (base "a" "b" (.app1 .sin (add (v "e") (mul (v "f") (v "x"))))) (v "m")) (.app1 .sin (add (v "e") (mul (v "f") (v "x"))))
    "d" "n" (by decide) (by decide) (by decide) (by decide)

example :
    let env : String → ℂ := fun k => if k = "x" ∨ k = "b" then 0 else if k = "e" then ((Real.pi / 2 : ℝ) : ℂ)
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_01_02_01Rule053FactorWeightedTrigMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_02_01Rule053FactorWeightedTrigMagnitude.body := by
  norm_num [rubi04_01_02_01Rule053FactorWeightedTrigMagnitude, rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec]

end OSR.Rubi
