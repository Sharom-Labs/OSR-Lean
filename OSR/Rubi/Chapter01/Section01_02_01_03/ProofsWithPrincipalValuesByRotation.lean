module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsDefinedAffinePowerShifts
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules002To027
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsRules002To027OfQuadraticPowerAndTwoLinearPowersByRewriting

@[expose] public section

/-!
# Rules of section 1.2.1.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n", "p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex_holds_with_principal_values :
    rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.HoldsWithPrincipalValuesWithHeads rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n", "p"]
    [("a", [([], -2)]), ("b", [([], -1)]), ("e", [([], 1)]), ("g", [([], 1)]), ("x", [([], -1)])]
    rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex_holds_with_principal_values :
    rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.HoldsWithPrincipalValuesWithHeads rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n", "p"]
    [("a", [([], -2)]), ("b", [([], -1)]), ("e", [([], 1)]), ("g", [([], 1)]), ("x", [([], -1)])]
    rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
