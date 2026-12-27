module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules041To048ByExpansion
public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedCubeRoots
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRule048
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRootSubstitutions
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion

@[expose] public section

/-!
# Rules of section 1.1.3.4 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -18)]), ("d", [([], 18)]), ("x", [([], -6)])]
    rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -18)]), ("d", [([], 18)]), ("x", [([], -6)])]
    rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("a", [([], -18)]), ("c", [([], -18)]), ("x", [([], -6)])]
    rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAnyCoefficients_holds_complex (by decide)

theorem rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_with_principal_values :
    rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.HoldsWithPrincipalValuesWithHeads rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -9)]), ("c", [([], -9)]), ("x", [([], -3)])]
    rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio_holds_with_principal_values :
    rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.HoldsWithPrincipalValuesWithHeads rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -9)]), ("c", [([], -9)]), ("x", [([], -3)])]
    rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_with_principal_values :
    rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], 18)]), ("d", [([], 18)]), ("x", [([], -6)])]
    rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_with_principal_values :
    rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "p"]
    []
    rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex (by decide)

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_with_principal_values :
    rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "p"]
    []
    rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_complex (by decide)

end OSR.Rubi
