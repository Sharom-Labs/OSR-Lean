module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter09.Section09_03.ProofsRules060To061OfBinomialInFunctionByRewriting

@[expose] public section

/-!
# Rules of section 9.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi09_03Rule060OneOverBinomialInFunctionRewriting_holds_with_principal_values :
    rubi09_03Rule060OneOverBinomialInFunctionRewriting.HoldsWithPrincipalValuesWithHeads rubi09_03Rule060OneOverBinomialInFunctionRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    []
    rubi09_03Rule060OneOverBinomialInFunctionRewriting_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi09_03Rule061OneOverBinomialInFunctionRewriting_holds_with_principal_values :
    rubi09_03Rule061OneOverBinomialInFunctionRewriting.HoldsWithPrincipalValuesWithHeads rubi09_03Rule061OneOverBinomialInFunctionRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    []
    rubi09_03Rule061OneOverBinomialInFunctionRewriting_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
