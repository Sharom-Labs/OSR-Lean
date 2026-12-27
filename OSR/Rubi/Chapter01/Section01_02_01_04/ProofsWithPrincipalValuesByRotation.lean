module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRule011
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRules009To010
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRule011QuadraticBinomialPowerTimesQuadraticPowerRewriting
import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules009To010ByRewriting

@[expose] public section

/-!
# Rules of section 1.2.1.4 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_04Rule009TwoQuadraticPowersRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_02_01_04Rule009TwoQuadraticPowersRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_02_01_04Rule009TwoQuadraticPowersRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p", "q"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_04Rule009TwoQuadraticPowersRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p", "q"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p", "q"]
    [("a", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
