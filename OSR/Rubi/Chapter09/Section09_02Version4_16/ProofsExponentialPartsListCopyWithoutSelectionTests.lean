module

public import OSR.Rubi.Chapter09.Section09_02Version4_16.StatedVersion4_16Rules001To018
import OSR.Toolkit.ExponentialDerivativeParts

@[expose] public section
noncomputable section

/-! # The list copy of exponential integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests : CalculusRule := { rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction with
    id := "integration.rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests"
    conditions := [.or (.ne (.var "b") (.int 0)) (.defined (.app1 .ln (.var "F")))] }

noncomputable def rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads : List HeadSemantics := [OSR.Heads.derivative]

theorem rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads, Heads.derivative],
    fun E hE => reductionHoldsForAllExponents_exponential_parts (.realWithHeads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads]) hE)⟩

theorem rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads, Heads.derivative],
    fun E hE => reductionHoldsForAllExponents_exponential_parts (.complexWithHeads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads]) hE)⟩

end OSR.Rubi
