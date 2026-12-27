module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsCubicBinomialCubeRootOverC
public import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsQuarticBinomialSquareRoot
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedCubeRoots
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRootSubstitutions

@[expose] public section

/-!
# Rules of section 1.1.3.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 18)]), ("d", [([], 18)]), ("x", [([], -6)])]
    rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_with_principal_values :
    rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.HoldsWithPrincipalValuesWithHeads rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -9)]), ("c", [([], -9)]), ("x", [([], -3)])]
    rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio_holds_with_principal_values :
    rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.HoldsWithPrincipalValuesWithHeads rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -9)]), ("c", [([], -9)]), ("x", [([], -3)])]
    rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
