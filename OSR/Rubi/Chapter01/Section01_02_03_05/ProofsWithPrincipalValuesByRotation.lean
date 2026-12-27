module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_03_05.ProofsPolynomialCuts

@[expose] public section

/-!
# Rules of section 1.2.3.5 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction_holds_with_principal_values :
    rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.HoldsWithPrincipalValuesWithHeads rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction_holds_with_principal_values :
    rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.HoldsWithPrincipalValuesWithHeads rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
