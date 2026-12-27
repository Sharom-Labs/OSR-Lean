module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 1.2.1.03Version4.16 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_with_principal_values :
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "p"]
    []
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex (by decide)

end OSR.Rubi
