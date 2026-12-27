module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules002To007
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_03_02.ProofsRules002To007OfPolynomialAndQuarticPowerByRewriting

@[expose] public section

/-!
# Rules of section 1.3.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)]), ("d", [([], 2)]), ("e", [([], 2)])]
    rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("d", [([], 2)]), ("e", [([], 2)])]
    rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)]), ("d", [([], 2)]), ("e", [([], 2)])]
    rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("d", [([], 2)]), ("e", [([], 2)])]
    rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
