module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRules006To016ByReduction
import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Rules of section 3.1.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_with_principal_values :
    rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.HoldsWithPrincipalValuesWithHeads rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    [("c", [(["n"], 2)]), ("e", [([], 4)]), ("x", [([], -2)])]
    rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_complex (by decide) (.inr fun _ => branchCutsAreThin_of_moves (by decide)) (.inl rfl)

theorem rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_with_principal_values :
    rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.HoldsWithPrincipalValuesWithHeads rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n"]
    [("c", [(["n"], 2)]), ("e", [([], 4)]), ("x", [([], -2)])]
    rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_complex (by decide) (.inr fun _ => branchCutsAreThin_of_moves (by decide)) (.inl rfl)

end OSR.Rubi
