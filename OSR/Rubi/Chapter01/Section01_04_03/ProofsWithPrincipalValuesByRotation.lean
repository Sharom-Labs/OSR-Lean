module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules036To045
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules036To045OfProductOfLinearAndSqrtCubicBinomialByExpansion

@[expose] public section

/-!
# Rules of section 1.4.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("a", [([], -18)]), ("c", [([], -6)]), ("x", [([], -6)])]
    rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_complex (by decide)

theorem rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated []
    [("a", [([], -18)]), ("c", [([], -6)]), ("e", [([], -6)]), ("x", [([], -6)])]
    rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_complex (by decide)

end OSR.Rubi
