module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules005To052
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter04.Section04_01_09.ProofsPartialFractions

@[expose] public section

/-!
# Rules of section 04.01.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_with_principal_values :
    rubi04_01_09Rule005OneOverTrinomialInSinExpansion.HoldsWithPrincipalValuesWithHeads rubi04_01_09Rule005OneOverTrinomialInSinExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_with_principal_values :
    rubi04_01_09Rule006OneOverTrinomialInCosExpansion.HoldsWithPrincipalValuesWithHeads rubi04_01_09Rule006OneOverTrinomialInCosExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_with_principal_values :
    rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.HoldsWithPrincipalValuesWithHeads rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_with_principal_values :
    rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.HoldsWithPrincipalValuesWithHeads rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

end OSR.Rubi
