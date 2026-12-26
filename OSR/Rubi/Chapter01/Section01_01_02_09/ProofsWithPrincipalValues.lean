module

public import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Toolkit.BranchCutShapes
public import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsDefinedLinearCoefficients

@[expose] public section

/-!
# Rules of section 01.01.02.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_with_principal_values :
    rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

end OSR.Rubi
