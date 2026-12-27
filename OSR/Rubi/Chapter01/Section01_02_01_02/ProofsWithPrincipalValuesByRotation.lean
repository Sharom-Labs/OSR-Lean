module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearAndCubeRootOfTrinomialOverC
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedFactoredQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedHalfRoot
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRule045AndUnreleasedRule129
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedUnreleasedRule130AndVersion4_16Rule125
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsFactoredQuadratic
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsHalfRoot
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsReciprocalQuadratic
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRule045AndUnreleasedRule129
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsUnreleasedRule130AndVersion4_16Rule125

@[expose] public section

/-!
# Rules of section 1.2.1.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "p"]
    [("a", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m"]
    [("a", [([], -4)]), ("d", [([], -2)]), ("x", [([], -2)])]
    rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "p"]
    [("c", [([], 4)]), ("d", [([], -2)]), ("x", [([], -2)])]
    rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_complex (by decide)

end OSR.Rubi
