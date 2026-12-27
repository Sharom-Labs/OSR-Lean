module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsCubicBinomialCubeRootOverC
public import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsMonomialPowerRootForEveryExponent
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113 -- shake: keep
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules035To046AndUnreleasedRules112To115
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsReductions
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules035To038AndUnreleasedRules112To115OfXPowerAndBinomialByExpansion

@[expose] public section

/-!
# Rules of section 1.1.3.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion_holds_complex :
    rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated []
    [("a", [([], -8)]), ("x", [([], -2)])]
    rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion_holds_off_all_cuts (by decide)

theorem rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("b", [([], 18)]), ("x", [([], -6)])]
    rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts_holds_complex :
    rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n", "p", "q"]
    [("b", [(["n"], -1)]), ("c", [([], 1)])]
    rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_02Rule035XPowerOverBinomialExpansion_holds_complex :
    rubi01_01_03_02Rule035XPowerOverBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule035XPowerOverBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n"]
    []
    rubi01_01_03_02Rule035XPowerOverBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_02Rule036XPowerOverBinomialExpansion_holds_complex :
    rubi01_01_03_02Rule036XPowerOverBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule036XPowerOverBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n"]
    []
    rubi01_01_03_02Rule036XPowerOverBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_02Rule037XPowerOverBinomialExpansion_holds_complex :
    rubi01_01_03_02Rule037XPowerOverBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule037XPowerOverBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n"]
    []
    rubi01_01_03_02Rule037XPowerOverBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_02Rule038XPowerOverBinomialExpansion_holds_complex :
    rubi01_01_03_02Rule038XPowerOverBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule038XPowerOverBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n"]
    []
    rubi01_01_03_02Rule038XPowerOverBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion_holds_complex :
    rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n"]
    []
    rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion_holds_complex :
    rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n"]
    []
    rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion_holds_complex :
    rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n"]
    []
    rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion_holds_complex :
    rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n"]
    []
    rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
