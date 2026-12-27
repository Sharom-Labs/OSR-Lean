module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsComplexScaledArcsineOfInverseQuarticBinomial
public import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsCubicBinomialCubeRootOverC
public import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsMonomialPowerRootForEveryExponent
public import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRule023OfInverseQuarticBinomial
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules005To029
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules008To022AndUnreleasedRules067To070
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules023To026AndVersion4_16Rule022 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules005To029ByExpansion
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules008To011AndUnreleasedRules067To070OfBinomialByExpansion
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules023To024AndVersion4_16Rule022OfSqrtQuarticBinomialInClosedForm

@[expose] public section

/-!
# Rules of section 1.1.3.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("a", [([], 6)]), ("b", [([], 6)])]
    rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients_holds_complex (by decide)

theorem rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm_holds_with_principal_values :
    rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 16)]), ("x", [([], -4)])]
    rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 18)]), ("x", [([], -6)])]
    rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n", "p", "q"]
    [("b", [(["n"], -1)]), ("c", [([], 1)])]
    rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n", "p", "q"]
    [("b", [(["n"], -1)]), ("c", [([], 1)])]
    rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01Rule008OneOverBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_01Rule008OneOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule008OneOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    []
    rubi01_01_03_01Rule008OneOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01Rule009OneOverBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_01Rule009OneOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule009OneOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    []
    rubi01_01_03_01Rule009OneOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01Rule010OneOverBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_01Rule010OneOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule010OneOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    []
    rubi01_01_03_01Rule010OneOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01Rule011OneOverBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_01Rule011OneOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule011OneOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    []
    rubi01_01_03_01Rule011OneOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    []
    rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    []
    rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    []
    rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    []
    rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
