module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsCubicBinomialCubeRootOverC
public import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsMonomialPowerRootForEveryExponent
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsReductions

@[expose] public section

/-!
# Rules of section 1.1.3.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("a", [([], -8)]), ("x", [([], -2)])]
    rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion_holds_complex (by decide)

theorem rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 18)]), ("x", [([], -6)])]
    rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n", "p", "q"]
    [("b", [(["n"], -1)]), ("c", [([], 1)])]
    rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
