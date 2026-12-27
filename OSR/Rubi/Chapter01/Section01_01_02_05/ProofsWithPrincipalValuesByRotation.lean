module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules017To019
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRules017To019InClosedForm

@[expose] public section

/-!
# Rules of section 1.1.2.5 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm_holds_with_principal_values :
    rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm.HoldsWithPrincipalValuesWithHeads rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -4)]), ("d", [([], 4)]), ("f", [([], 4)]), ("x", [([], -2)])]
    rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_holds_with_principal_values :
    rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm.HoldsWithPrincipalValuesWithHeads rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -4)]), ("c", [([], -4)]), ("e", [([], -4)]), ("x", [([], -2)])]
    rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
