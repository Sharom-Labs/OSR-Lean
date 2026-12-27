module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_02.ProofsRules006To007OfXPowerAndPowerOfLinearInArcsinh
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 7.1.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_complex :
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n"]
    []
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_off_all_cuts (by decide)

end OSR.Rubi
