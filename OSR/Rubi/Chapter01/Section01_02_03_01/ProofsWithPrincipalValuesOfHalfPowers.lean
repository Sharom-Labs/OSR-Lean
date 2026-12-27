module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_01.ProofsHalfPowerExpansionsOffCut
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Expansions of section 1.2.3.1 in half powers of `x`, with principal values

The proof on the domain of the half power holds for the turned branch too (`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_01Rule006OneOverTrinomialExpansionHalfPowerOffCut_holds_with_principal_values :
    rubi01_02_03_01Rule006OneOverTrinomialExpansionHalfPowerOffCut.HoldsWithPrincipalValuesWithHeads rubi01_02_03_01Rule006OneOverTrinomialExpansionHalfPowerOffCut.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_02_03_01Rule006OneOverTrinomialExpansionHalfPowerOffCut_holds_complex.1
    (fun _ E => branchCutsAreThin_of_moves (by decide)) (.inl rfl) fun E _ δ h0 h1 =>
      rubi01_02_03_01Rule006OneOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.turned_of_pos E h0 h1)
        (root_defined_of_pow_defined_of_not_int_turned E δ)

end OSR.Rubi
