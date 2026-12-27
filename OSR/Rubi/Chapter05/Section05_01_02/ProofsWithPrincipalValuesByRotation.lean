module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_02.ProofsRule013XPowerTimesPowerOfLinearInArcsinSubstitution
public import OSR.Rubi.Chapter05.Section05_01_02.ProofsRules014To016OfXPower
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 5.1.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_with_principal_values :
    rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n"]
    []
    rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_complex (by decide)

theorem rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_with_principal_values :
    rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n"]
    []
    rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_complex (by decide)

end OSR.Rubi
