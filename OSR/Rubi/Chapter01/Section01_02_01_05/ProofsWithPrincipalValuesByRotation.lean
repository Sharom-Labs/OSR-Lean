module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules028To041WithPowersOfQuadratic
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsQuotientBySquareRoot

@[expose] public section

/-!
# Rules of section 1.2.1.5 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_with_principal_values :
    rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution.HoldsWithPrincipalValuesWithHeads rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("d", [([], 2)]), ("e", [([], 2)]), ("f", [([], 2)])]
    rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
