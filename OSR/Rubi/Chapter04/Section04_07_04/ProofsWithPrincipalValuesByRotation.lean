module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.ProofsRule006CosPowerTimesSinPowerRewriting
public import OSR.Rubi.Chapter04.Section04_07_04.ProofsRule007TwoSinPowersRewriting
public import OSR.Rubi.Chapter04.Section04_07_04.ProofsRule033CosPowerTimesTwoSinPowersRewriting
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 4.7.4 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_complex :
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "p"]
    []
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_off_all_cuts (by decide)

theorem rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_complex :
    rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["n", "p"]
    []
    rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_off_all_cuts (by decide)

theorem rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_complex :
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "p"]
    []
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_off_all_cuts (by decide)

end OSR.Rubi
