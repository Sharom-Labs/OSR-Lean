module

public import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules001To025
public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules056To069AndVersion4_16Rule053
public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsVersion4_16Rules049To069
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules039To052AndVersion4_16Rules036To046
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules039To052AndVersion4_16Rules036To046InClosedForm

@[expose] public section

/-!
# Rules of section 1.1.1.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -6)]), ("b", [([], -6)])]
    rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_01_03Rule039SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm_holds_with_principal_values :
    rubi01_01_01_03Rule039SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm.HoldsWithPrincipalValuesWithHeads rubi01_01_01_03Rule039SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 2)])]
    rubi01_01_01_03Rule039SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("c", [([], -6)]), ("d", [([], -6)])]
    rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -6)]), ("b", [([], -6)])]
    rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("c", [([], -6)]), ("d", [([], -6)])]
    rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm_holds_with_principal_values :
    rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm.HoldsWithPrincipalValuesWithHeads rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 2)])]
    rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
