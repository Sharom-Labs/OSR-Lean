module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.StatedRule014AndVersion4_16Rule011WithFunctionsInPlaceOfConstants
public import OSR.Rubi.Chapter02.Section02_01.StatedRules004To007
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter02.Section02_01.ProofsRule014AndVersion4_16Rule011WithFunctionsInPlaceOfConstants
import OSR.Rubi.Chapter02.Section02_01.ProofsRules004To007OfExpInClosedForm

@[expose] public section

/-!
# Rules of section 2.1 with principal values, for every base of the exponentials

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  A base `F` with the weight `k e` becomes `F ^ exp(-δ k)`, which is off the cut
also for a negative number `F`, and a coefficient `f` in its exponents with the weight `k i` becomes `exp(δ k) f`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_01Rule007LinearPowerTimesExpClosedForm_holds_with_principal_values :
    rubi02_01Rule007LinearPowerTimesExpClosedForm.HoldsWithPrincipalValuesWithHeads rubi02_01Rule007LinearPowerTimesExpClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["c", "d", "g", "k", "m"]
    [("F", [(["#e"], 1)]), ("e", [(["#i"], 1)]), ("f", [(["#i"], 1)])]
    rubi02_01Rule007LinearPowerTimesExpClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables_holds_with_principal_values :
    rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables.HoldsWithPrincipalValuesWithHeads rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n", "p", "v", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("g", [(["#i"], 1)])]
    rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
