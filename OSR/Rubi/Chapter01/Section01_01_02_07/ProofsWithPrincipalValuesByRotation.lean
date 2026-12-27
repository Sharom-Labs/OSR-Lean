module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsLinearAndCubeRootOfQuadraticOverC
public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsLinearAndFourthRootOfQuadratic
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedFactoredQuadratic
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedHalfRoot
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRule027
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRule064
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsFactoredQuadratic
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsHalfRoot
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsReciprocalQuadratic
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRule027LinearPowerTimesQuadraticBinomialPowerRewriting
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRule064LinearPowerTimesQuadraticBinomialPowerRewriting

@[expose] public section

/-!
# Rules of section 1.1.2.7 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n", "p"]
    [("a", [([], -4)]), ("c", [([], -2)]), ("x", [([], -2)])]
    rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_07Rule049OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_02_07Rule049OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_02_07Rule049OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi01_01_02_07Rule049OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -12)]), ("d", [([], 6)]), ("x", [([], -6)])]
    rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n", "p"]
    [("a", [([], 4)]), ("d", [([], -2)]), ("x", [([], 2)])]
    rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 4)]), ("c", [([], -2)]), ("x", [([], -2)])]
    rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 4)]), ("c", [([], -2)]), ("x", [([], -2)])]
    rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["n", "p"]
    [("b", [([], 4)]), ("c", [([], -2)]), ("x", [([], -2)])]
    rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_complex (by decide)

theorem rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts_holds_with_principal_values :
    rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n", "p"]
    [("a", [([], 4)]), ("d", [([], -2)]), ("x", [([], 2)])]
    rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
