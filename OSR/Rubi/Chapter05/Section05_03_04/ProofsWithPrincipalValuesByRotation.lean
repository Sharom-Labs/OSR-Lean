module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsSquaredQuadraticPartialFractionsWithoutSelection
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules115To116 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules115To116OfXAndQuadraticBinomialSquaredByExpansion

@[expose] public section

/-!
# Rules of section 5.3.4 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionAnyCoefficients_holds_with_principal_values :
    rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["p"]
    [("c", [([], 2)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionAnyCoefficients_holds_complex (by decide)

theorem rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_with_principal_values :
    rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["p"]
    [("c", [([], 2)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_complex (by decide)

theorem rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionAnyCoefficients_holds_with_principal_values :
    rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["p"]
    [("c", [([], 2)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionAnyCoefficients_holds_complex (by decide)

theorem rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_with_principal_values :
    rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["p"]
    [("c", [([], 2)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_complex (by decide)

end OSR.Rubi
