module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules020To060
public import OSR.Toolkit.SeparatePowerMagnitude
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeightedScaleMagnitude

@[expose] public section

/-! # Factor the constant magnitude from the weighted tangent or cotangent power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

/-- Extract the scale's magnitude; keep the signed or complex phase of the original base. -/
def rubi04_03_02_01Rule059FactorWeightedTrigMagnitude : CalculusRule :=
  { rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewriting with
    id := "integration.rubi04_03_02_01Rule059FactorWeightedTrigMagnitude"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:55"
    result := mul (.pow (magnitude (v "c")) (v "n")) (v "I1")
    integrals := [("I1", mul (.pow (base "a" "b" (.app1 .tan (add (v "e") (mul (v "f") (v "x"))))) (v "m"))
      (normalized (v "c") (.pow (mul (v "d") (.app1 .tan (add (v "e") (mul (v "f") (v "x"))))) (v "p")) (v "n")))]
    conditions := [] }

theorem rubi04_03_02_01Rule059FactorWeightedTrigMagnitude_holds_real :
    rubi04_03_02_01Rule059FactorWeightedTrigMagnitude.HoldsForAllExponents .real :=
  weighted_scale_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real
    (.pow (base "a" "b" (.app1 .tan (add (v "e") (mul (v "f") (v "x"))))) (v "m")) (.pow (mul (v "d") (.app1 .tan (add (v "e") (mul (v "f") (v "x"))))) (v "p"))
    "c" "n" (by decide) (by decide) (by decide) (by decide)

example :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "b" then 0 else if k = "e" then Real.pi / 4
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_03_02_01Rule059FactorWeightedTrigMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_03_02_01Rule059FactorWeightedTrigMagnitude.body := by
  have hs : Real.sin (Real.pi / 4) ≠ 0 := by
    simp [Real.sin_pi_div_four]
  have hc : Real.cos (Real.pi / 4) ≠ 0 := by
    simp [Real.cos_pi_div_four]
  have ht : Real.tan (Real.pi / 4) = 1 := by
    simp [Real.tan_pi_div_four]
  norm_num [← Complex.ofReal_div, rubi04_03_02_01Rule059FactorWeightedTrigMagnitude, rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, hs, hc, ht]

theorem rubi04_03_02_01Rule059FactorWeightedTrigMagnitude_holds_complex :
    rubi04_03_02_01Rule059FactorWeightedTrigMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  weighted_scale_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex
    (.pow (base "a" "b" (.app1 .tan (add (v "e") (mul (v "f") (v "x"))))) (v "m")) (.pow (mul (v "d") (.app1 .tan (add (v "e") (mul (v "f") (v "x"))))) (v "p"))
    "c" "n" (by decide) (by decide) (by decide) (by decide)

example :
    let env : String → ℂ := fun k => if k = "x" ∨ k = "b" then 0 else if k = "e" then ((Real.pi / 4 : ℝ) : ℂ)
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_03_02_01Rule059FactorWeightedTrigMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_03_02_01Rule059FactorWeightedTrigMagnitude.body := by
  have hs : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; simp [Real.sin_pi_div_four]
  have hc : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]; simp [Real.cos_pi_div_four]
  have ht : Complex.tan ((Real.pi / 4 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_tan]; simp [Real.tan_pi_div_four]
  norm_num [← Complex.ofReal_div, rubi04_03_02_01Rule059FactorWeightedTrigMagnitude, rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, hs, hc, ht]

/-- Extract the scale's magnitude; keep the signed or complex phase of the original base. -/
def rubi04_03_02_01Rule060FactorWeightedTrigMagnitude : CalculusRule :=
  { rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewriting with
    id := "integration.rubi04_03_02_01Rule060FactorWeightedTrigMagnitude"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:56"
    result := mul (.pow (magnitude (v "c")) (v "n")) (v "I1")
    integrals := [("I1", mul (.pow (base "a" "b" (.app1 .cot (add (v "e") (mul (v "f") (v "x"))))) (v "m"))
      (normalized (v "c") (.pow (mul (v "d") (.app1 .cot (add (v "e") (mul (v "f") (v "x"))))) (v "p")) (v "n")))]
    conditions := [] }

theorem rubi04_03_02_01Rule060FactorWeightedTrigMagnitude_holds_real :
    rubi04_03_02_01Rule060FactorWeightedTrigMagnitude.HoldsForAllExponents .real :=
  weighted_scale_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real
    (.pow (base "a" "b" (.app1 .cot (add (v "e") (mul (v "f") (v "x"))))) (v "m")) (.pow (mul (v "d") (.app1 .cot (add (v "e") (mul (v "f") (v "x"))))) (v "p"))
    "c" "n" (by decide) (by decide) (by decide) (by decide)

example :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "b" then 0 else if k = "e" then Real.pi / 4
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_03_02_01Rule060FactorWeightedTrigMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_03_02_01Rule060FactorWeightedTrigMagnitude.body := by
  have hs : Real.sin (Real.pi / 4) ≠ 0 := by
    simp [Real.sin_pi_div_four]
  have hc : Real.cos (Real.pi / 4) ≠ 0 := by
    simp [Real.cos_pi_div_four]
  have ht : Real.cot (Real.pi / 4) = 1 := by
    change FieldInterpretation.real.fn .cot (Real.pi / 4) = 1
    rw [TrigAndExpLaws.real.cot_eq]
    dsimp [FieldInterpretation.real]
    rw [Real.cos_pi_div_four, ← Real.sin_pi_div_four, mul_inv_cancel₀ hs]
  norm_num [← Complex.ofReal_div, rubi04_03_02_01Rule060FactorWeightedTrigMagnitude, rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, hs, hc, ht]

theorem rubi04_03_02_01Rule060FactorWeightedTrigMagnitude_holds_complex :
    rubi04_03_02_01Rule060FactorWeightedTrigMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  weighted_scale_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex
    (.pow (base "a" "b" (.app1 .cot (add (v "e") (mul (v "f") (v "x"))))) (v "m")) (.pow (mul (v "d") (.app1 .cot (add (v "e") (mul (v "f") (v "x"))))) (v "p"))
    "c" "n" (by decide) (by decide) (by decide) (by decide)

example :
    let env : String → ℂ := fun k => if k = "x" ∨ k = "b" then 0 else if k = "e" then ((Real.pi / 4 : ℝ) : ℂ)
      else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_03_02_01Rule060FactorWeightedTrigMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_03_02_01Rule060FactorWeightedTrigMagnitude.body := by
  have hs : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; simp [Real.sin_pi_div_four]
  have hc : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]; simp [Real.cos_pi_div_four]
  have ht : Complex.cot ((Real.pi / 4 : ℝ) : ℂ) = 1 := by
    rw [Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self]
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four] at hs
    exact hs
  norm_num [← Complex.ofReal_div, rubi04_03_02_01Rule060FactorWeightedTrigMagnitude, rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, hs, hc, ht]

end OSR.Rubi
