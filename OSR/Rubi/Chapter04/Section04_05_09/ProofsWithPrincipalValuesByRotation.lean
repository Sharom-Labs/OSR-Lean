module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.ProofsRule001PowerOfTrinomialInSecRewriting
public import OSR.Rubi.Chapter04.Section04_05_09.ProofsRule002PowerOfTrinomialInCscRewriting
public import OSR.Rubi.Chapter04.Section04_05_09.ProofsRule011SecPowerTimesPowerOfTrinomialInSecRewriting
public import OSR.Rubi.Chapter04.Section04_05_09.ProofsRule012CscPowerTimesPowerOfTrinomialInCscRewriting
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 4.5.9 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_with_principal_values :
    rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["n", "n2", "p"]
    []
    rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_with_principal_values :
    rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["n", "n2", "p"]
    []
    rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_with_principal_values :
    rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "n2", "p"]
    []
    rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_complex (by decide)

theorem rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_with_principal_values :
    rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "n2", "p"]
    []
    rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_complex (by decide)

end OSR.Rubi
