module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRule061
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter03.Section03_03.ProofsRule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting
import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Rules of section 3.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_with_principal_values :
    rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.HoldsWithPrincipalValuesWithHeads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "n", "p"]
    [("c", [(["n"], -1)]), ("d", [([], 1)])]
    rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_complex (by decide) (.inr fun _ => branchCutsAreThin_of_moves (by decide)) (.inl rfl)

end OSR.Rubi
