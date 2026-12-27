module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_11.StatedOffCutFactor
public import OSR.Toolkit.ConstantMonomialScale
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Constant scaling of a monomial times a trigonometric weight -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Pull out the scale of the monomial without adding a cut on `x`. -/
def rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCutsConstantScale : CalculusRule :=
  { rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCuts with
    id := "integration.rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCutsConstantScale"
    result := .app2 .mul (.pow (.var "e") (.var "m")) (.var "I1")
    conditions := constantMonomialScaleConditions
    offCutComplex := []
    description := "RUBI 4.3.11 #15: constant monomial scale over ℂ" }

noncomputable def rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCutsConstantScale.heads : List HeadSemantics := []

theorem rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCutsConstantScale_holds_complex :
    rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCutsConstantScale.HoldsForAllExponentsWithHeads rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCutsConstantScale.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCutsConstantScale.heads], fun E _ =>
    constant_monomial_scale_holds_complex E _⟩

theorem rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCutsConstantScale_instance :
    IntegralCutPointInstance rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCutsConstantScale (.var "x") (constantMonomialScaleEnv false) (-1) := by
  constant_monomial_scale_instance rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCutsConstantScale rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCuts

/-- Pull out the scale of the monomial without adding a cut on `x`. -/
def rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCutsConstantScale : CalculusRule :=
  { rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCuts with
    id := "integration.rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCutsConstantScale"
    result := .app2 .mul (.pow (.var "e") (.var "m")) (.var "I1")
    conditions := constantMonomialScaleConditions
    offCutComplex := []
    description := "RUBI 4.3.11 #16: constant monomial scale over ℂ" }

noncomputable def rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCutsConstantScale.heads : List HeadSemantics := []

theorem rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCutsConstantScale_holds_complex :
    rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCutsConstantScale.HoldsForAllExponentsWithHeads rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCutsConstantScale.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCutsConstantScale.heads], fun E _ =>
    constant_monomial_scale_holds_complex E _⟩

theorem rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCutsConstantScale_instance :
    IntegralCutPointInstance rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCutsConstantScale (.var "x") (constantMonomialScaleEnv true) (-1) := by
  constant_monomial_scale_instance rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCutsConstantScale rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCuts

end OSR.Rubi
