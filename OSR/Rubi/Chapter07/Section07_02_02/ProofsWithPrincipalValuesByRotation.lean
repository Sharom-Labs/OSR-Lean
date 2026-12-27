module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_02.ProofsRules006To007OfXPowerAndPowerOfLinearInArccosh
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 7.2.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_with_principal_values :
    rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n"]
    []
    rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_complex (by decide)

end OSR.Rubi
