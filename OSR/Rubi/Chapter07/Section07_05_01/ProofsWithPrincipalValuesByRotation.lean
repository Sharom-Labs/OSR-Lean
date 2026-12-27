module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter07.Section07_05_01.ProofsRules011To013OfLinearByReduction

@[expose] public section

/-!
# Rules of section 7.5.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_05_01Rule011LinearInArcsechOverLinearReduction_holds_with_principal_values :
    rubi07_05_01Rule011LinearInArcsechOverLinearReduction.HoldsWithPrincipalValuesWithHeads rubi07_05_01Rule011LinearInArcsechOverLinearReduction.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("d", [([], 2)]), ("e", [([], 2)])]
    rubi07_05_01Rule011LinearInArcsechOverLinearReduction_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi07_05_01Rule013LinearInArccschOverLinearReduction_holds_with_principal_values :
    rubi07_05_01Rule013LinearInArccschOverLinearReduction.HoldsWithPrincipalValuesWithHeads rubi07_05_01Rule013LinearInArccschOverLinearReduction.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("d", [([], 2)]), ("e", [([], 2)])]
    rubi07_05_01Rule013LinearInArccschOverLinearReduction_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
