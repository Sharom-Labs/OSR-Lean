module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.ProofsRules026To028OfLinearPowerByReduction
public import OSR.Rubi.Chapter02.Section02_03.ProofsRules032To105AndVersion4_16Rule028OfLinearPowerAndExpOfBinomialInUnevaluated
public import OSR.Rubi.Chapter02.Section02_03.ProofsRules078To102
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 2.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_with_principal_values :
    rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["a", "b", "c", "d", "m"]
    []
    rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_complex (by decide)

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate_holds_with_principal_values :
    rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["n", "v"]
    [("a", [([], 1)])]
    rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate_holds_complex (by decide)

theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate_holds_with_principal_values :
    rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.HoldsWithPrincipalValuesWithHeads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["v", "w"]
    []
    rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
