module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.ProofsRule001PowerOfTrinomialInSinRewriting
public import OSR.Rubi.Chapter04.Section04_01_09.ProofsRule002PowerOfTrinomialInCosRewriting
public import OSR.Rubi.Chapter04.Section04_01_09.ProofsRule007SinPowerTimesPowerOfTrinomialInSinRewriting
public import OSR.Rubi.Chapter04.Section04_01_09.ProofsRule008CosPowerTimesPowerOfTrinomialInCosRewriting
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 4.1.9 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_with_principal_values :
    rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["n", "n2", "p"]
    []
    rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_with_principal_values :
    rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["n", "n2", "p"]
    []
    rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_with_principal_values :
    rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "n2", "p"]
    []
    rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_with_principal_values :
    rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "n2", "p"]
    []
    rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_complex (by decide)

end OSR.Rubi
