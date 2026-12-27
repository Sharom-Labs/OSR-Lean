module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_02.ProofsRule013XPowerTimesPowerOfLinearInArcsinSubstitution
public import OSR.Rubi.Chapter05.Section05_01_02.ProofsRules014To016OfXPower
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 5.1.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_complex :
    rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n"]
    []
    rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_off_all_cuts (by decide)

theorem rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_complex :
    rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n"]
    []
    rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_off_all_cuts (by decide)

end OSR.Rubi
