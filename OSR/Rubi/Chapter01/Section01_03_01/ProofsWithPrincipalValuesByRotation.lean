module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.ProofsRules002To018OfCubicPowerAndLinearPowerByRewriting
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules004To015
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_03_01.ProofsRules004To015OfCubicPowerByRewriting

@[expose] public section

/-!
# Rules of section 1.3.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_01Rule004CubicPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_03_01Rule004CubicPowerRewritingAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["p"]
    [("a", [([], 6)]), ("b", [([], 6)]), ("d", [([], 6)])]
    rubi01_03_01Rule004CubicPowerRewritingAnyCoefficients_holds_complex (by decide)

theorem rubi01_03_01Rule012LinearPowerTimesCubicPowerRewritingNondegenerate_holds_with_principal_values :
    rubi01_03_01Rule012LinearPowerTimesCubicPowerRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "p"]
    []
    rubi01_03_01Rule012LinearPowerTimesCubicPowerRewritingNondegenerate_holds_complex (by decide)

theorem rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "p"]
    [("a", [([], 6)]), ("b", [([], 6)]), ("d", [([], 6)])]
    rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingAnyCoefficients_holds_complex (by decide)

end OSR.Rubi
