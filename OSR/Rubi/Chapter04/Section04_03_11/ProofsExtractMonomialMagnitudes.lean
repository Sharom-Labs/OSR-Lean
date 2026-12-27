module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules019To020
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
def rubi04_03_11Rule019ExtractMonomialMagnitude : CalculusRule :=
  { rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewriting with
    id := "integration.rubi04_03_11Rule019ExtractMonomialMagnitude"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:15"
    result := mul (.pow (magnitude (v "e")) (v "m")) (v "I1")
    integrals := [("I1", mul (normalized (v "e") (v "x") (v "m")) (binomialTrigPower .tan))]
    conditions := [] }

theorem rubi04_03_11Rule019ExtractMonomialMagnitude_holds_real :
    rubi04_03_11Rule019ExtractMonomialMagnitude.HoldsForAllExponents .real :=
  monomial_magnitude_reduction_holds InterpretationLaws.real MagnitudePowerTransfer.real (binomialTrigPower .tan)

theorem rubi04_03_11Rule019ExtractMonomialMagnitude_holds_complex :
    rubi04_03_11Rule019ExtractMonomialMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  monomial_magnitude_reduction_holds InterpretationLaws.complex MagnitudePowerTransfer.complex (binomialTrigPower .tan)

example : ScaledPowerExample rubi04_03_11Rule019ExtractMonomialMagnitude := by
  refine scaledPowerExample _ .tan rfl rfl ?_
  change 0 < 3 + Real.tan (Real.pi / 4)
  rw [Real.tan_pi_div_four]
  norm_num

example :
    let env : String → ℂ := fun k => if k = "c" then (0 : ℂ) else if k = "d" then 0
      else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_03_11Rule019ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_03_11Rule019ExtractMonomialMagnitude.body := by
  norm_num [rubi04_03_11Rule019ExtractMonomialMagnitude, rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.ofReal_div, Complex.sin_pi_div_two,
    Complex.cos_pi_div_two, Complex.tan, Complex.cot]

/-- Extract only the magnitude of `e`; the trigonometric weight is unchanged. -/
def rubi04_03_11Rule020ExtractMonomialMagnitude : CalculusRule :=
  { rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewriting with
    id := "integration.rubi04_03_11Rule020ExtractMonomialMagnitude"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:16"
    result := mul (.pow (magnitude (v "e")) (v "m")) (v "I1")
    integrals := [("I1", mul (normalized (v "e") (v "x") (v "m")) (binomialTrigPower .cot))]
    conditions := [] }

theorem rubi04_03_11Rule020ExtractMonomialMagnitude_holds_real :
    rubi04_03_11Rule020ExtractMonomialMagnitude.HoldsForAllExponents .real :=
  monomial_magnitude_reduction_holds InterpretationLaws.real MagnitudePowerTransfer.real (binomialTrigPower .cot)

theorem rubi04_03_11Rule020ExtractMonomialMagnitude_holds_complex :
    rubi04_03_11Rule020ExtractMonomialMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  monomial_magnitude_reduction_holds InterpretationLaws.complex MagnitudePowerTransfer.complex (binomialTrigPower .cot)

example : ScaledPowerExample rubi04_03_11Rule020ExtractMonomialMagnitude := by
  refine scaledPowerExample _ .cot rfl rfl ?_
  change 0 < 3 + FieldInterpretation.real.fn .cot (Real.pi / 4)
  rw [TrigAndExpLaws.real.cot_eq]
  dsimp [FieldInterpretation.real]
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  positivity

example :
    let env : String → ℂ := fun k => if k = "c" then ((Real.pi / 2 : ℝ) : ℂ) else if k = "d" then 0
      else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_03_11Rule020ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_03_11Rule020ExtractMonomialMagnitude.body := by
  norm_num [rubi04_03_11Rule020ExtractMonomialMagnitude, rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.ofReal_div, Complex.sin_pi_div_two,
    Complex.cos_pi_div_two, Complex.tan, Complex.cot]

end OSR.Rubi
