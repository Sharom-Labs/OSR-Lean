module

public import Mathlib.Data.Real.Basic
public import OSR.Toolkit.RubiProvenance
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsQuarticExpansionWithoutOrder
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedQuarterPowers
import all OSR.Rubi.Chapter01.Section01_01_03_02.ProofsQuarticExpansionWithoutOrder
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules041To050OfXPowerAndBinomialByExpansion

@[expose] public section

/-!
# The expansion of section 1.1.3.2 in quarter powers of `x`, with principal values

Where the conditions make `n / 4` an integer, the exponents of the expansion are integers wherever those of the integrand are
(`holdsWithPrincipalValuesWithHeads_of_turned_of_integers`).  Without that condition `x` stays off the cut.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_02Rule041XPowerOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned_of_integers [(.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))), (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))), (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 4) (.int (-1)))))] (by decide)
    (fun E env hc hi => by
      obtain ⟨k, hk⟩ := exists_integer_of_int (hc _ (.head _))
      exact quarter_powers_follow_shifted hk (hi (.var "m") (mem_of_isOneOf (by decide))))
    rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E _ δ h0 h1 => rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.turned E h0 h1)

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder_holds_with_principal_values :
    rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned_of_integers [(.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))), (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))), (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 4) (.int (-1)))))] (by decide)
    (fun E env hc hi => by
      obtain ⟨k, hk⟩ := exists_integer_of_int (hc _ (.head _))
      exact quarter_powers_follow_shifted hk (hi (.var "m") (mem_of_isOneOf (by decide))))
    rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E _ δ h0 h1 => quartic_expansion_integral_holds (InterpretationLawsNearPoint.turned E h0 h1)

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder_holds_with_principal_values :
    rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder_holds_complex.1
    (fun _ E => branchCutsAreThin_of_moves (by decide)) (.inl rfl) fun E _ δ h0 h1 => by
      have L := InterpretationLawsNearPoint.turned E h0 h1
      refine quartic_expansion_holds_of_laws L _ _ (fun env t hC hF => ?_) fun env => exprValue_undefinedOnBranchCutsOf_x L.toInterpretationLaws _ _
      have h := termIsDefined_and_quarticCoordinate_of_undefinedOnBranchCutsOf_x E h0 h1 (env "n") hF
      rw [Function.update_self] at h
      exact ⟨hC, h⟩

end OSR.Rubi
