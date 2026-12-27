module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules001To002
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules001To026InClosedForm

@[expose] public section

/-!
# Rules of section 4.1.12 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate_holds_with_principal_values :
    rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.HoldsWithPrincipalValuesWithHeads rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("d", [([], 4)]), ("e", [([], -2)]), ("f", [([], -2)])]
    rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate_holds_with_principal_values :
    rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.HoldsWithPrincipalValuesWithHeads rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("d", [([], 4)]), ("e", [([], -2)]), ("f", [([], -2)])]
    rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
