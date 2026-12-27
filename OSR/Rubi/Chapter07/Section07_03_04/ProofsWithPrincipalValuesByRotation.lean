module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules115To116
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules115To116OfXAndQuadraticBinomialSquaredByExpansion

@[expose] public section

/-!
# Rules of section 7.3.4 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAnyCoefficients_holds_complex :
    rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["p"]
    [("c", [([], 2)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAnyCoefficients_holds_off_all_cuts (by decide)

theorem rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAnyCoefficients_holds_complex :
    rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["p"]
    [("c", [([], 2)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAnyCoefficients_holds_off_all_cuts (by decide)

end OSR.Rubi
