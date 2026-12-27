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
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_complex :
    rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["n", "n2", "p"]
    []
    rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_off_all_cuts (by decide)

theorem rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_complex :
    rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["n", "n2", "p"]
    []
    rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_off_all_cuts (by decide)

theorem rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_complex :
    rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2", "p"]
    []
    rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_off_all_cuts (by decide)

theorem rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_complex :
    rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2", "p"]
    []
    rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_off_all_cuts (by decide)

end OSR.Rubi
