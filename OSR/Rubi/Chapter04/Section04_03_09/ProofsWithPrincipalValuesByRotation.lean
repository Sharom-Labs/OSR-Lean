module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.ProofsRule001PowerOfTrinomialInTanRewriting
public import OSR.Rubi.Chapter04.Section04_03_09.ProofsRule002PowerOfTrinomialInCotRewriting
public import OSR.Rubi.Chapter04.Section04_03_09.ProofsRule015TanPowerTimesPowerOfTrinomialInTanRewriting
public import OSR.Rubi.Chapter04.Section04_03_09.ProofsRule016CotPowerTimesPowerOfTrinomialInCotRewriting
public import OSR.Rubi.Chapter04.Section04_03_09.ProofsRule021CotPowerTimesPowerOfTrinomialInTanRewriting
public import OSR.Rubi.Chapter04.Section04_03_09.ProofsRule022TanPowerTimesPowerOfTrinomialInCotRewriting
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 4.3.9 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_with_principal_values :
    rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["n", "n2", "p"]
    []
    rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_with_principal_values :
    rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["n", "n2", "p"]
    []
    rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_with_principal_values :
    rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "n2", "p"]
    []
    rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_with_principal_values :
    rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "n2", "p"]
    []
    rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_with_principal_values :
    rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "n2", "p"]
    []
    rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_with_principal_values :
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "n2", "p"]
    []
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex (by decide)

end OSR.Rubi
