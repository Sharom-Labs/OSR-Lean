module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsHalfPowerExpansionsOffCut
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRule038XPowerTimesBinomialTimesBinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules065To066OfXPowerAndBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules067To068OfXPowerAndBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules039To044OfXPowerAndBinomialOverBinomialOrTrinomial -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules039To041OfXPowerAndBinomialByExpansion
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules042To044OfXPowerAndBinomialByExpansion
import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Rules of section 1.2.3.4 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate_holds_complex :
    rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2", "p"]
    []
    rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate_holds_off_all_cuts (by decide)

theorem rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion_holds_complex :
    rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion_holds_off_all_cuts (by decide)

theorem rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_holds_complex :
    rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n", "n2"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_holds_off_all_cuts (by decide) (.inr fun _ => branchCutsAreThin_of_moves (by decide)) (.inl rfl)

theorem rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion_holds_complex :
    rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2"]
    [("a", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion_holds_off_all_cuts (by decide)

theorem rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion_holds_complex :
    rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion_holds_off_all_cuts (by decide)

theorem rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_holds_complex :
    rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n", "n2"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_holds_off_all_cuts (by decide) (.inr fun _ => branchCutsAreThin_of_moves (by decide)) (.inl rfl)

theorem rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion_holds_complex :
    rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2"]
    [("a", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion_holds_off_all_cuts (by decide)

theorem rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_complex :
    rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2", "p"]
    []
    rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_off_all_cuts (by decide)

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_complex :
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2", "p"]
    []
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_off_all_cuts (by decide)

end OSR.Rubi
