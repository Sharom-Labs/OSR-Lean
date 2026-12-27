module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_11.StatedRules013To014
public import OSR.Toolkit.RealScaledPowerReduction
public import OSR.Toolkit.SeparatePowerMagnitude
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialMagnitudeReduction

@[expose] public section

/-! # Scale a monomial by its constant magnitude without changing its phase -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

/-- Extract only the magnitude of `e`; the trigonometric weight is unchanged. -/
def rubi04_05_11Rule013ExtractMonomialMagnitude : CalculusRule :=
  { rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewriting with
    id := "integration.rubi04_05_11Rule013ExtractMonomialMagnitude"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:13"
    result := mul (.pow (magnitude (v "e")) (v "m")) (v "I1")
    integrals := [("I1", mul (normalized (v "e") (v "x") (v "m")) (binomialTrigPower .sec))]
    conditions := [] }

theorem rubi04_05_11Rule013ExtractMonomialMagnitude_holds_real :
    rubi04_05_11Rule013ExtractMonomialMagnitude.HoldsForAllExponents .real :=
  monomial_magnitude_reduction_holds InterpretationLaws.real MagnitudePowerTransfer.real (binomialTrigPower .sec)

theorem rubi04_05_11Rule013ExtractMonomialMagnitude_holds_complex :
    rubi04_05_11Rule013ExtractMonomialMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  monomial_magnitude_reduction_holds InterpretationLaws.complex MagnitudePowerTransfer.complex (binomialTrigPower .sec)

example : ScaledPowerExample rubi04_05_11Rule013ExtractMonomialMagnitude := by
  refine scaledPowerExample _ .sec rfl rfl ?_
  change 0 < 3 + FieldInterpretation.real.fn .sec (Real.pi / 4)
  rw [TrigAndExpLaws.real.sec_eq]
  dsimp [FieldInterpretation.real]
  rw [Real.cos_pi_div_four]
  positivity

example :
    let env : String → ℂ := fun k => if k = "c" then (0 : ℂ) else if k = "d" then 0
      else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_05_11Rule013ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_11Rule013ExtractMonomialMagnitude.body := by
  norm_num [rubi04_05_11Rule013ExtractMonomialMagnitude, rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.ofReal_div, Complex.sin_pi_div_two,
    Complex.cos_pi_div_two, ComplexFunctions.sec, ComplexFunctions.csc]

/-- Extract only the magnitude of `e`; the trigonometric weight is unchanged. -/
def rubi04_05_11Rule014ExtractMonomialMagnitude : CalculusRule :=
  { rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewriting with
    id := "integration.rubi04_05_11Rule014ExtractMonomialMagnitude"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:14"
    result := mul (.pow (magnitude (v "e")) (v "m")) (v "I1")
    integrals := [("I1", mul (normalized (v "e") (v "x") (v "m")) (binomialTrigPower .csc))]
    conditions := [] }

theorem rubi04_05_11Rule014ExtractMonomialMagnitude_holds_real :
    rubi04_05_11Rule014ExtractMonomialMagnitude.HoldsForAllExponents .real :=
  monomial_magnitude_reduction_holds InterpretationLaws.real MagnitudePowerTransfer.real (binomialTrigPower .csc)

theorem rubi04_05_11Rule014ExtractMonomialMagnitude_holds_complex :
    rubi04_05_11Rule014ExtractMonomialMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  monomial_magnitude_reduction_holds InterpretationLaws.complex MagnitudePowerTransfer.complex (binomialTrigPower .csc)

example : ScaledPowerExample rubi04_05_11Rule014ExtractMonomialMagnitude := by
  refine scaledPowerExample _ .csc rfl rfl ?_
  change 0 < 3 + FieldInterpretation.real.fn .csc (Real.pi / 4)
  rw [TrigAndExpLaws.real.csc_eq]
  dsimp [FieldInterpretation.real]
  rw [Real.sin_pi_div_four]
  positivity

example :
    let env : String → ℂ := fun k => if k = "c" then ((Real.pi / 2 : ℝ) : ℂ) else if k = "d" then 0
      else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_05_11Rule014ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_11Rule014ExtractMonomialMagnitude.body := by
  norm_num [rubi04_05_11Rule014ExtractMonomialMagnitude, rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.ofReal_div, Complex.sin_pi_div_two,
    Complex.cos_pi_div_two, ComplexFunctions.sec, ComplexFunctions.csc]

end OSR.Rubi
