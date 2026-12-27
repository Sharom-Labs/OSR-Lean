module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules005To034
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter04.Section04_03_09.ProofsPartialFractions

@[expose] public section

/-!
# Rules of section 04.03.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_with_principal_values :
    rubi04_03_09Rule005OneOverTrinomialInTanExpansion.HoldsWithPrincipalValuesWithHeads rubi04_03_09Rule005OneOverTrinomialInTanExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_with_principal_values :
    rubi04_03_09Rule006OneOverTrinomialInCotExpansion.HoldsWithPrincipalValuesWithHeads rubi04_03_09Rule006OneOverTrinomialInCotExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_with_principal_values :
    rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.HoldsWithPrincipalValuesWithHeads rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_with_principal_values :
    rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.HoldsWithPrincipalValuesWithHeads rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

end OSR.Rubi
