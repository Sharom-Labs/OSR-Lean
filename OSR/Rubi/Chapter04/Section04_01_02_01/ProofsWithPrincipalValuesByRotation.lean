module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsSineEllipticPiWithNormalizedRadicands
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules073To081 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules076To081OfSqrtOfLinearInSinAndSqrtSinInClosedForm

@[expose] public section

/-!
# Rules of section 4.1.2.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands_holds_with_principal_values :
    rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands.HoldsWithPrincipalValuesWithHeads rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], -2)])]
    rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_holds_with_principal_values :
    rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.HoldsWithPrincipalValuesWithHeads rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("b", [([], -2)])]
    rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm_holds_with_principal_values :
    rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.HoldsWithPrincipalValuesWithHeads rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
