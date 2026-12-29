module

public import OSR.Rubi.Chapter06.Section06_03_11.StatedRules015To016
public import OSR.Toolkit.HyperbolicScaledPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WithoutHeads

/-! # Real hyperbolic scale extractions on the whole source domain -/

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The published rule only requires the parameters to be independent of `x`. -/
def rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAsPrinted : CalculusRule :=
  { rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting with
    id := "integration.rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAsPrinted"
    legacyId := none
    conditions := [] }

def rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `e=-1`, `m=1/2` and `x=-1`, the written residual contains an undefined signed square root. -/
theorem rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAsPrinted_not_holds_real :
    ¬ rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAsPrinted.heads .real :=
  hyperbolic_scaled_power_not_holds _ .tanh (by simp) rfl rfl rfl rfl rfl rfl (by simp [binomialHyperbolicWeight, rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAsPrinted, rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting])

/-- Extract the scale into a locally constant quotient without changing the source. -/
def rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAbsoluteBase : CalculusRule :=
  scaledPowerReduction { rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting with legacyId := none, offCutComplex := [] } "e" "m" (binomialHyperbolicWeight .tanh)

def rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAbsoluteBase.heads : List HeadSemantics := []

theorem rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAbsoluteBase_holds_real :
    rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAbsoluteBase.HoldsForAllExponentsWithHeads rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAbsoluteBase.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
  scaledPowerReduction_holds _ _ _ _ (by decide) (by decide) rfl rfl rfl (by decide)

/-- The negative source coordinate excluded by the signed residual is on this chart. -/
theorem rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAbsoluteBase_instance :
    DefinedWithPowers .real .real (Function.update hyperbolicScaleWitness "x" (-1)) rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAbsoluteBase.body :=
  hyperbolicScaleWitness_body .tanh (by simp) (by norm_num)

/-- The published rule only requires the parameters to be independent of `x`. -/
def rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAsPrinted : CalculusRule :=
  { rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting with
    id := "integration.rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAsPrinted"
    legacyId := none
    conditions := [] }

def rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `e=-1`, `m=1/2` and `x=-1`, the written residual contains an undefined signed square root. -/
theorem rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAsPrinted_not_holds_real :
    ¬ rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAsPrinted.heads .real :=
  hyperbolic_scaled_power_not_holds _ .coth (by simp) rfl rfl rfl rfl rfl rfl (by simp [binomialHyperbolicWeight, rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAsPrinted, rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting])

/-- Extract the scale into a locally constant quotient without changing the source. -/
def rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAbsoluteBase : CalculusRule :=
  scaledPowerReduction { rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting with legacyId := none, offCutComplex := [] } "e" "m" (binomialHyperbolicWeight .coth)

def rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAbsoluteBase.heads : List HeadSemantics := []

theorem rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAbsoluteBase_holds_real :
    rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAbsoluteBase.HoldsForAllExponentsWithHeads rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAbsoluteBase.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
  scaledPowerReduction_holds _ _ _ _ (by decide) (by decide) rfl rfl rfl (by decide)

/-- The negative source coordinate excluded by the signed residual is on this chart. -/
theorem rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAbsoluteBase_instance :
    DefinedWithPowers .real .real (Function.update hyperbolicScaleWitness "x" (-1)) rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAbsoluteBase.body :=
  hyperbolicScaleWitness_body .coth (by simp) (by norm_num)

end OSR.Rubi
