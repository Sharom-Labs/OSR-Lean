module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules027To040OfLinearInSin
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 4.1.1.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    []
    rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
