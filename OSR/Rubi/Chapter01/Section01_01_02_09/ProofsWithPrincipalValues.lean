module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsDefinedLinearCoefficients
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch

@[expose] public section

/-!
# Rules of section 01.01.02.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_complex :
    rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

end OSR.Rubi
