module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules032To105AndVersion4_16Rule028
import OSR.FractionalPower.PrincipalValues.RulesWithScaledFunctions
import OSR.Rubi.Chapter02.Section02_03.ProofsRules032To105AndVersion4_16Rule028OfLinearPowerAndExpOfBinomialInUnevaluated

@[expose] public section

/-!
# Rules of section 2.3 with principal values, with weights for function variables

Each theorem follows from the old theorem of the rule (`holdsWithPrincipalValuesWithHeads_of_rotated_functions`).  The old theorem holds for
every reading of a function variable such as `u(x)`, so also for a number times that reading.  The first list names a new parameter for that number.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting_holds_with_principal_values :
    rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.HoldsWithPrincipalValuesWithHeads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("v", "factor of v"), ("w", "factor of w")] []
    [("F", [(["#e"], 1)]), ("G", [(["#e"], 1)]), ("factor of v", [(["#i"], 1)]), ("factor of w", [(["#i"], 1)])]
    rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

end OSR.Rubi
