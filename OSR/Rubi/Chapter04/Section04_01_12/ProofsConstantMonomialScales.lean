module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedOffCutFactor
public import OSR.Toolkit.ConstantMonomialScale
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Constant scaling of a monomial times a trigonometric weight -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Pull out the scale of the monomial without adding a cut on `x`. -/
def rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale : CalculusRule :=
  { rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale"
    result := .app2 .mul (.pow (.var "e") (.var "m")) (.var "I1")
    conditions := constantMonomialScaleConditions
    offCutComplex := []
    description := "RUBI 4.1.12 #29: constant monomial scale over ℂ" }

noncomputable def rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale.heads : List HeadSemantics := []

theorem rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale_holds_complex :
    rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale.HoldsForAllExponentsWithHeads rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale.heads], fun E _ =>
    constant_monomial_scale_holds_complex E _⟩

theorem rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale_instance :
    IntegralCutPointInstance rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale (.var "x") (constantMonomialScaleEnv false) (-1) := by
  constant_monomial_scale_instance rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts

/-- Pull out the scale of the monomial without adding a cut on `x`. -/
def rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale : CalculusRule :=
  { rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale"
    result := .app2 .mul (.pow (.var "e") (.var "m")) (.var "I1")
    conditions := constantMonomialScaleConditions
    offCutComplex := []
    description := "RUBI 4.1.12 #30: constant monomial scale over ℂ" }

noncomputable def rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale.heads : List HeadSemantics := []

theorem rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale_holds_complex :
    rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale.HoldsForAllExponentsWithHeads rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale.heads], fun E _ =>
    constant_monomial_scale_holds_complex E _⟩

theorem rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale_instance :
    IntegralCutPointInstance rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale (.var "x") (constantMonomialScaleEnv false) (-1) := by
  constant_monomial_scale_instance rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts

/-- Pull out the scale of the monomial without adding a cut on `x`. -/
def rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale : CalculusRule :=
  { rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale"
    result := .app2 .mul (.pow (.var "e") (.var "m")) (.var "I1")
    conditions := constantMonomialScaleConditions
    offCutComplex := []
    description := "RUBI 4.1.12 #63: constant monomial scale over ℂ" }

noncomputable def rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale.heads : List HeadSemantics := []

theorem rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale_holds_complex :
    rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale.HoldsForAllExponentsWithHeads rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale.heads], fun E _ =>
    constant_monomial_scale_holds_complex E _⟩

theorem rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale_instance :
    IntegralCutPointInstance rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale (.var "x") (constantMonomialScaleEnv false) (-1) := by
  constant_monomial_scale_instance rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCutsConstantScale rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts

/-- Pull out the scale of the monomial without adding a cut on `x`. -/
def rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale : CalculusRule :=
  { rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale"
    result := .app2 .mul (.pow (.var "e") (.var "m")) (.var "I1")
    conditions := constantMonomialScaleConditions
    offCutComplex := []
    description := "RUBI 4.1.12 #64: constant monomial scale over ℂ" }

noncomputable def rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale.heads : List HeadSemantics := []

theorem rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale_holds_complex :
    rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale.HoldsForAllExponentsWithHeads rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale.heads], fun E _ =>
    constant_monomial_scale_holds_complex E _⟩

theorem rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale_instance :
    IntegralCutPointInstance rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale (.var "x") (constantMonomialScaleEnv false) (-1) := by
  constant_monomial_scale_instance rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCutsConstantScale rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts

end OSR.Rubi
