module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsComplexSquareRootRewritings
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearAndFourthRootOfQuadratic
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRule101
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules072To120
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules072To120ByRewriting

@[expose] public section

/-!
# Rules of section 1.1.2.8 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("a", [([], 4)]), ("c", [([], 2)]), ("x", [([], 2)])]
    rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionAnyCoefficients_holds_complex (by decide)

theorem rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant_holds_with_principal_values :
    rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 4)]), ("c", [([], -2)]), ("x", [([], -2)])]
    rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("b", [([], 4)]), ("c", [([], -2)]), ("x", [([], -2)])]
    rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAnyCoefficients_holds_complex (by decide)

end OSR.Rubi
