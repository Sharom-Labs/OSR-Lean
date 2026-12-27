module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsIndependentConstantBases
public import OSR.Rubi.Chapter01.Section01_04_01.StatedLocallyConstantFactor -- shake: keep
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_04_01.ProofsLocallyConstantFactor
import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules001To026ByRewriting
import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules034To039OfTwoFunctionPowersByRewriting

@[expose] public section

/-!
# Rules of section 1.4.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_with_principal_values :
    rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n"]
    [("a", [([], 1)]), ("b", [([], 1)]), ("c", [([], 1)]), ("d", [([], 1)])]
    rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_complex (by decide)

theorem rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_with_principal_values :
    rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n"]
    [("a", [([], 1)]), ("c", [([], 1)]), ("v", [([], 1)])]
    rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_complex (by decide)

theorem rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases_holds_with_principal_values :
    rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases.HoldsWithPrincipalValuesWithHeads rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n"]
    [("a", [([], 1)]), ("c", [([], 1)]), ("v", [([], 1)])]
    rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting_holds_with_principal_values :
    rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m"]
    [("a", [([], 1)]), ("b", [([], 1)])]
    rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting_holds_complex (by decide)

theorem rubi01_04_01Rule034TwoFunctionPowersRewriting_holds_with_principal_values :
    rubi01_04_01Rule034TwoFunctionPowersRewriting.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n"]
    [("b", [([], 1)])]
    rubi01_04_01Rule034TwoFunctionPowersRewriting_holds_complex (by decide)

end OSR.Rubi
