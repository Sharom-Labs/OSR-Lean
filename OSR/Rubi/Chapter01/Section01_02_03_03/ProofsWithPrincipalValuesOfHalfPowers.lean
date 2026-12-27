module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsHalfPowerExpansionsOffCut
public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules023To025OfBinomialAndTrinomialByExpansion
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules026To028OfTrinomial
import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Expansions of section 1.2.3.3 in half powers of `x`, with principal values

The proof on the domain of the half power holds for the turned branch too (`holdsWithPrincipalValuesWithHeads_of_turned`).
Off that domain the conditions make `n / 2` an integer where `n` is one (`holdsWithPrincipalValues_of_turned_of_integers`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_with_principal_values :
    rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned_of_integers [(.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] (by decide)
    (fun env hc hi e he => by
      obtain rfl := List.mem_singleton.1 he
      exact exists_integer_of_int (hc _ (.tail _ (.tail _ (.tail _ (.head _))))))
    fun δ h0 h1 => rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)
      

theorem rubi01_02_03_03Rule027BinomialOverTrinomialExpansion_holds_with_principal_values :
    rubi01_02_03_03Rule027BinomialOverTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned_of_integers [(.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] (by decide)
    (fun env hc hi e he => by
      have hj := exists_integer_of_int ((hc _ (.tail _ (.head _))).resolve_left (fun h => h.2 ((hi (.var "n") (mem_of_isOneOf (by decide))).imp fun _ hk => (intValue?_eq_some_iff _ _).2 hk)))
      obtain rfl := List.mem_singleton.1 he
      exact hj)
    fun δ h0 h1 => rubi01_02_03_03Rule027BinomialOverTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)
      (root_defined_of_pow_defined_of_not_int_turned _ δ)

theorem rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut_holds_with_principal_values :
    rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut.HoldsWithPrincipalValuesWithHeads rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut_holds_complex.1
    (fun _ E => branchCutsAreThin_of_moves (by decide)) (.inl rfl) fun E _ δ h0 h1 =>
      rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.turned_of_pos E h0 h1)
        (root_defined_of_pow_defined_of_not_int_turned E δ)

end OSR.Rubi
