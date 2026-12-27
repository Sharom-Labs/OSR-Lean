module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules038To039OfCscPowerAndTwoPowersOfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules024To033
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules024To033OfCscInClosedForm

@[expose] public section

/-!
# Rules of section 4.5.2.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm_holds_with_principal_values :
    rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.HoldsWithPrincipalValuesWithHeads rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_with_principal_values :
    rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "p"]
    []
    rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_complex (by decide)

end OSR.Rubi
