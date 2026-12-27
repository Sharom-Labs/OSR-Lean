module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsDoubleArctanOfInverseQuarticTrinomial
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRule043QuarticTrinomialPowerRewriting
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules029To033AndVersion4_16Rules003To004
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules016To041OfSqrtQuarticTrinomialInClosedForm

@[expose] public section

/-!
# Rules of section 1.2.2.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerate_holds_with_principal_values :
    rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "p"]
    [("b", [([], 4)]), ("c", [([], 8)]), ("x", [([], -2)])]
    rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
