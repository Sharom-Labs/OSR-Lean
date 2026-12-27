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
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_with_principal_values :
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "p"]
    []
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_with_principal_values :
    rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["n", "p"]
    []
    rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_with_principal_values :
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "p"]
    []
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_complex (by decide)

end OSR.Rubi
