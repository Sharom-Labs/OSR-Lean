module

public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules013To014
public import OSR.Toolkit.HyperbolicScaledPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WithoutHeads

/-! # Real hyperbolic scale extractions on the whole source domain -/

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The published rule only requires the parameters to be independent of `x`. -/
def rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAsPrinted : CalculusRule :=
  { rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting with
    id := "integration.rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAsPrinted"
    legacyId := none
    conditions := [] }

def rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `e=-1`, `m=1/2` and `x=-1`, the written residual contains an undefined signed square root. -/
theorem rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAsPrinted_not_holds_real :
    ¬ rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAsPrinted.heads .real :=
  hyperbolic_scaled_power_not_holds _ .sech (by simp) rfl rfl rfl rfl rfl rfl (by simp [binomialHyperbolicWeight, rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAsPrinted, rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting])

/-- Extract the scale into a locally constant quotient without changing the source. -/
def rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAbsoluteBase : CalculusRule :=
  scaledPowerReduction { rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting with legacyId := none, offCutComplex := [] } "e" "m" (binomialHyperbolicWeight .sech)

def rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAbsoluteBase.heads : List HeadSemantics := []

theorem rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAbsoluteBase_holds_real :
    rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAbsoluteBase.HoldsForAllExponentsWithHeads rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAbsoluteBase.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
  scaledPowerReduction_holds _ _ _ _ (by decide) (by decide) rfl rfl rfl (by decide)

/-- The negative source coordinate excluded by the signed residual is on this chart. -/
theorem rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAbsoluteBase_instance :
    DefinedWithPowers .real .real (Function.update hyperbolicScaleWitness "x" (-1)) rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingAbsoluteBase.body :=
  hyperbolicScaleWitness_body .sech (by simp) (by norm_num)

/-- The published rule only requires the parameters to be independent of `x`. -/
def rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAsPrinted : CalculusRule :=
  { rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting with
    id := "integration.rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAsPrinted"
    legacyId := none
    conditions := [] }

def rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `e=-1`, `m=1/2` and `x=-1`, the written residual contains an undefined signed square root. -/
theorem rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAsPrinted_not_holds_real :
    ¬ rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAsPrinted.heads .real :=
  hyperbolic_scaled_power_not_holds _ .csch (by simp) rfl rfl rfl rfl rfl rfl (by simp [binomialHyperbolicWeight, rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAsPrinted, rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting])

/-- Extract the scale into a locally constant quotient without changing the source. -/
def rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAbsoluteBase : CalculusRule :=
  scaledPowerReduction { rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting with legacyId := none, offCutComplex := [] } "e" "m" (binomialHyperbolicWeight .csch)

def rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAbsoluteBase.heads : List HeadSemantics := []

theorem rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAbsoluteBase_holds_real :
    rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAbsoluteBase.HoldsForAllExponentsWithHeads rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAbsoluteBase.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
  scaledPowerReduction_holds _ _ _ _ (by decide) (by decide) rfl rfl rfl (by decide)

/-- The negative source coordinate excluded by the signed residual is on this chart. -/
theorem rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAbsoluteBase_instance :
    DefinedWithPowers .real .real (Function.update hyperbolicScaleWitness "x" (-1)) rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingAbsoluteBase.body :=
  hyperbolicScaleWitness_body .csch (by simp) (by norm_num)

end OSR.Rubi
