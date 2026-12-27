module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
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

theorem rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads, Heads.derivative],
    fun E hE => reductionHoldsForAllExponents_exponential_parts (.complexWithHeads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTestsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.withConstantsOffCut with id := "integration.rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTestsWithConstantsOffCut" }

/-- The heads of `rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTestsWithConstantsOffCut`. -/
noncomputable def rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTestsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads

theorem rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTestsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTestsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTestsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads] <;> decide) rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests_holds_off_all_cuts

end OSR.Rubi
