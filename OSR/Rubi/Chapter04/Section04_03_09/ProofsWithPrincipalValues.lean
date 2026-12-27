module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules005To034
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter04.Section04_03_09.ProofsPartialFractions

@[expose] public section

/-!
# Rules of section 04.03.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_complex :
    rubi04_03_09Rule005OneOverTrinomialInTanExpansion.HoldsForAllExponentsWithHeads rubi04_03_09Rule005OneOverTrinomialInTanExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_complex :
    rubi04_03_09Rule006OneOverTrinomialInCotExpansion.HoldsForAllExponentsWithHeads rubi04_03_09Rule006OneOverTrinomialInCotExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_complex :
    rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.HoldsForAllExponentsWithHeads rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_complex :
    rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.HoldsForAllExponentsWithHeads rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

end OSR.Rubi
