module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules011To034AndUnreleasedRules031To036
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter05.Section05_05_01.ProofsRules011To012OfLinearByReduction

@[expose] public section

/-!
# Rules of section 5.5.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_05_01Rule011LinearInArcsecOverLinearReduction_holds_with_principal_values :
    rubi05_05_01Rule011LinearInArcsecOverLinearReduction.HoldsWithPrincipalValuesWithHeads rubi05_05_01Rule011LinearInArcsecOverLinearReduction.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("d", [([], 2)]), ("e", [([], 2)])]
    rubi05_05_01Rule011LinearInArcsecOverLinearReduction_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi05_05_01Rule012LinearInArccscOverLinearReduction_holds_with_principal_values :
    rubi05_05_01Rule012LinearInArccscOverLinearReduction.HoldsWithPrincipalValuesWithHeads rubi05_05_01Rule012LinearInArccscOverLinearReduction.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("d", [([], 2)]), ("e", [([], 2)])]
    rubi05_05_01Rule012LinearInArccscOverLinearReduction_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
