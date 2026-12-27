module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules026To036OfSinPowerByRewriting
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules010To018
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules010To018InClosedForm

@[expose] public section

/-!
# Rules of section 4.1.2.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedForm_holds_with_principal_values :
    rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedForm.HoldsWithPrincipalValuesWithHeads rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_with_principal_values :
    rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m", "n", "p"]
    [("g", [([], 1)])]
    rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_complex (by decide)

end OSR.Rubi
