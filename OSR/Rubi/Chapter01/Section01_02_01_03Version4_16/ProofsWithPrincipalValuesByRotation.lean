module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 1.2.1.03Version4.16 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex :
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "p"]
    []
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts (by decide)

end OSR.Rubi
