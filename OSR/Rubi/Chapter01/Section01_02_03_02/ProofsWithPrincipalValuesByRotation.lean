module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules025To034
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRules025To034OfXPowerAndTrinomialByExpansion

@[expose] public section

/-!
# Rules of section 1.2.3.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "n2"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficients_holds_complex (by decide)

end OSR.Rubi
