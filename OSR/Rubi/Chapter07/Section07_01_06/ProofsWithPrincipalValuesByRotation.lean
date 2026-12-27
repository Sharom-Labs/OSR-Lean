module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules005To009
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter07.Section07_01_06.ProofsRules005To009OfSqrtOfLinearInArcsinhOfQuadraticBinomialInClosedForm

@[expose] public section

/-!
# Rules of section 7.1.6 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_with_principal_values :
    rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.HoldsWithPrincipalValuesWithHeads rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
