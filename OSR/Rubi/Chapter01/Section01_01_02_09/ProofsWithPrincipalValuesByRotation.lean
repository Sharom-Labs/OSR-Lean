module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsDefinedLinearCoefficients
public import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsFactoringAnIntegerQuadraticPower
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRule025 -- shake: keep
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules003To100
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting
import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules003To100OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting

@[expose] public section

/-!
# Rules of section 1.1.2.9 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n", "p"]
    [("a", [([], 2)]), ("c", [([], 2)])]
    rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower_holds_with_principal_values :
    rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.HoldsWithPrincipalValuesWithHeads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n", "p"]
    [("a", [([], 2)]), ("c", [([], 2)])]
    rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_with_principal_values :
    rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n"]
    [("d", [([], 2)]), ("e", [([], 2)])]
    rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_with_principal_values :
    rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n"]
    [("d", [([], 2)]), ("e", [([], 2)])]
    rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("b", [([], 4)]), ("c", [([], -2)]), ("e", [([], -2)]), ("x", [([], -2)])]
    rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAnyCoefficients_holds_complex (by decide)

end OSR.Rubi
