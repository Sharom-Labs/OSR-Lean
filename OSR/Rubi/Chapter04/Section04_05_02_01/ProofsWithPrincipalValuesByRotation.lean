module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRule035
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRule035SqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormPart2

@[expose] public section

/-!
# Rules of section 4.5.2.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_02_01Rule035SqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm_holds_with_principal_values :
    rubi04_05_02_01Rule035SqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.HoldsWithPrincipalValuesWithHeads rubi04_05_02_01Rule035SqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi04_05_02_01Rule035SqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
