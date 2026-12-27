module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_03.ProofsRules001To008OfTanPowerByRewriting
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 4.3.2.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_with_principal_values :
    rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "p"]
    [("g", [([], 1)])]
    rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_complex (by decide)

end OSR.Rubi
