module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsEllipticEWithComplexQuadraticSlopes
public import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules019To025WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules033To050ByExpansion
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules008To052 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules008To049InClosedForm
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules045To052OfSqrtQuadraticBinomialInClosedForm

@[expose] public section

/-!
# Rules of section 1.1.2.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_with_principal_values :
    rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("c", [([], 2)]), ("d", [([], 2)])]
    rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate_holds_with_principal_values :
    rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 4)]), ("d", [([], 4)]), ("x", [([], -2)])]
    rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 6)]), ("b", [([], 6)])]
    rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 6)]), ("b", [([], 6)])]
    rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 6)]), ("b", [([], 6)])]
    rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 6)]), ("b", [([], 6)])]
    rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule043OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_with_principal_values :
    rubi01_01_02_03Rule043OneOverTwoSqrtsOfQuadraticBinomialClosedForm.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule043OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 4)]), ("c", [([], -4)]), ("x", [([], -2)])]
    rubi01_01_02_03Rule043OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_with_principal_values :
    rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 4)]), ("d", [([], 4)]), ("x", [([], -2)])]
    rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_with_principal_values :
    rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 4)]), ("d", [([], 4)]), ("x", [([], -2)])]
    rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale_holds_with_principal_values :
    rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 4)]), ("d", [([], 4)]), ("x", [([], -2)])]
    rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
