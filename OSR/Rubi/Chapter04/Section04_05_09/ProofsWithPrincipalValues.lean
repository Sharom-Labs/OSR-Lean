module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules005To028
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter04.Section04_05_09.ProofsPartialFractions

@[expose] public section

/-!
# Rules of section 04.05.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_with_principal_values :
    rubi04_05_09Rule005OneOverTrinomialInSecExpansion.HoldsWithPrincipalValuesWithHeads rubi04_05_09Rule005OneOverTrinomialInSecExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_with_principal_values :
    rubi04_05_09Rule006OneOverTrinomialInCscExpansion.HoldsWithPrincipalValuesWithHeads rubi04_05_09Rule006OneOverTrinomialInCscExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_with_principal_values :
    rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.HoldsWithPrincipalValuesWithHeads rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_with_principal_values :
    rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.HoldsWithPrincipalValuesWithHeads rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

end OSR.Rubi
