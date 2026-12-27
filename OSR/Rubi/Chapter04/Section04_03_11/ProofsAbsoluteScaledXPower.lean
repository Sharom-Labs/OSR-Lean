module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules019To020
public import OSR.Toolkit.RealScaledPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Extract the real scale from the power of x without a sign guard. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Extract the scale from the power of `x` wherever the source has a value. -/
def rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAbsoluteBase : CalculusRule :=
  scaledPowerReduction rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewriting "e" "m" (binomialTrigPower .tan)

theorem rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAbsoluteBase_holds_real : rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  scaledPowerReduction_holds _ _ _ _ (by decide) (by decide) rfl rfl rfl (by decide)

/-- At `x = -1`, the source square root exists and the signed unscaled root does not. -/
theorem rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAbsoluteBase_instance : ScaledPowerExample rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAbsoluteBase := by
  refine scaledPowerExample _ .tan rfl rfl ?_
  change 0 < 3 + Real.tan (Real.pi/4)
  rw [Real.tan_pi_div_four]
  norm_num

/-- Extract the scale from the power of `x` wherever the source has a value. -/
def rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAbsoluteBase : CalculusRule :=
  scaledPowerReduction rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewriting "e" "m" (binomialTrigPower .cot)

theorem rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAbsoluteBase_holds_real : rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  scaledPowerReduction_holds _ _ _ _ (by decide) (by decide) rfl rfl rfl (by decide)

/-- At `x = -1`, the source square root exists and the signed unscaled root does not. -/
theorem rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAbsoluteBase_instance : ScaledPowerExample rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAbsoluteBase := by
  refine scaledPowerExample _ .cot rfl rfl ?_
  change 0 < 3 + FieldInterpretation.real.fn .cot (Real.pi/4)
  rw [TrigAndExpLaws.real.cot_eq]
  change 0 < 3 + Real.cos (Real.pi/4) * (Real.sin (Real.pi/4))⁻¹
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  positivity

end OSR.Rubi
