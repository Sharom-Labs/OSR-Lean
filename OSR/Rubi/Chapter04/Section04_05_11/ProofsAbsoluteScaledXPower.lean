module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_11.StatedRules013To014
public import OSR.Toolkit.RealScaledPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Extract the real scale from the power of x without a sign guard. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Extract the scale from the power of `x` wherever the source has a value. -/
def rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAbsoluteBase : CalculusRule :=
  scaledPowerReduction rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewriting "e" "m" (binomialTrigPower .sec)

theorem rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAbsoluteBase_holds_real : rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  scaledPowerReduction_holds _ _ _ _ (by decide) (by decide) rfl rfl rfl (by decide)

/-- At `x = -1`, the source square root exists and the signed unscaled root does not. -/
theorem rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAbsoluteBase_instance : ScaledPowerExample rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAbsoluteBase := by
  refine scaledPowerExample _ .sec rfl rfl ?_
  change 0 < 3 + FieldInterpretation.real.fn .sec (Real.pi/4)
  rw [TrigAndExpLaws.real.sec_eq]
  change 0 < 3 + (Real.cos (Real.pi/4))⁻¹
  rw [Real.cos_pi_div_four]
  positivity

/-- Extract the scale from the power of `x` wherever the source has a value. -/
def rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAbsoluteBase : CalculusRule :=
  scaledPowerReduction rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewriting "e" "m" (binomialTrigPower .csc)

theorem rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAbsoluteBase_holds_real : rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  scaledPowerReduction_holds _ _ _ _ (by decide) (by decide) rfl rfl rfl (by decide)

/-- At `x = -1`, the source square root exists and the signed unscaled root does not. -/
theorem rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAbsoluteBase_instance : ScaledPowerExample rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAbsoluteBase := by
  refine scaledPowerExample _ .csc rfl rfl ?_
  change 0 < 3 + FieldInterpretation.real.fn .csc (Real.pi/4)
  rw [TrigAndExpLaws.real.csc_eq]
  change 0 < 3 + (Real.sin (Real.pi/4))⁻¹
  rw [Real.sin_pi_div_four]
  positivity

end OSR.Rubi
