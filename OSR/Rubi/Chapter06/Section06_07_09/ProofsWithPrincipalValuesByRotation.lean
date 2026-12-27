module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRules080To096
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter06.Section06_07_09.ProofsRules003To091ByReduction

@[expose] public section

/-!
# Rules of section 6.7.9 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting_holds_with_principal_values :
    rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n"]
    [("a", [([], 1)]), ("b", [([], 1)])]
    rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting_holds_complex (by decide)

theorem rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting_holds_with_principal_values :
    rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n"]
    [("a", [([], 1)]), ("b", [([], 1)])]
    rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting_holds_complex (by decide)

end OSR.Rubi
