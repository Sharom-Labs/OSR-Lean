module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRule024
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_03_06.ProofsRule024XPowerTimesPolynomialOverTrinomialExpansion

@[expose] public section

/-!
# Rules of section 01.02.03.06 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAnyCoefficients_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAnyCoefficients_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

end OSR.Rubi
