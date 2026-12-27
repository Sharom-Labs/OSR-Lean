module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRule059WithFunctionsInPlaceOfConstants
import OSR.FractionalPower.PrincipalValues.RulesWithScaledFunctions
import OSR.Rubi.Chapter09.Section09_03.ProofsRule059WithFunctionsInPlaceOfConstants

@[expose] public section

/-!
# Rules of section 9.3 with principal values, with weights for function variables

Each theorem follows from the old theorem of the rule (`holdsWithPrincipalValuesWithHeads_of_rotated_functions`).  The old theorem holds for
every reading of a function variable such as `u(x)`, so also for a number times that reading.  The first list names a new parameter for that number.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables_holds_with_principal_values :
    rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables.HoldsWithPrincipalValuesWithHeads rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("v", "factor of v")] []
    [("a", [([], 4)]), ("factor of v", [([], 2)])]
    rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

end OSR.Rubi
