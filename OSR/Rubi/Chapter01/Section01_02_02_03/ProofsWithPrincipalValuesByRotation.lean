module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsComplexExteriorScaledEllipticE
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsDoubleArctanOfWeightedInverseQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules051To060WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules081To098ByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsUnreleasedRules093To095OfProductOfQuadraticBinomialAndSqrtQuarticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRule085
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules015To081AndUnreleasedRule094
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106 -- shake: keep
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules064To076OfQuarticPowerOverQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules088To114OfPowersOfQuadraticBinomialAndQuartic -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormPart2
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules015To081AndUnreleasedRule094ByExpansion
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules061To066WithPowersOfQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules067To072OfQuadraticBinomialByExpansion
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules073To080WithPowersOfQuadraticBinomial

@[expose] public section

/-!
# Rules of section 1.2.2.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate_holds_with_principal_values :
    rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_complex (by decide)

theorem rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_with_principal_values :
    rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("a", [([], -6)]), ("b", [([], -2)]), ("c", [([], 2)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_complex (by decide)

theorem rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_with_principal_values :
    rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("a", [([], -8)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_complex (by decide)

theorem rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_with_principal_values :
    rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)]), ("d", [([], 2)]), ("e", [([], 2)])]
    rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_with_principal_values :
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], -8)]), ("b", [([], -4)]), ("d", [([], 2)]), ("e", [([], 6)]), ("x", [([], -2)])]
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_with_principal_values :
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], -8)]), ("d", [([], 2)]), ("e", [([], 6)]), ("x", [([], -2)])]
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_with_principal_values :
    rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("c", [([], 16)]), ("d", [([], -8)]), ("x", [([], -4)])]
    rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_with_principal_values :
    rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], -8)]), ("b", [([], -4)]), ("d", [([], 2)]), ("e", [([], 6)]), ("x", [([], -2)])]
    rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_with_principal_values :
    rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], -8)]), ("d", [([], 2)]), ("e", [([], 6)]), ("x", [([], -2)])]
    rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_03UnreleasedRule099OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03UnreleasedRule099OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03UnreleasedRule099OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_02_03UnreleasedRule099OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
