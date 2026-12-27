module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules025To034
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRules025To034OfXPowerAndTrinomialByExpansion

@[expose] public section

/-!
# Rules of section 01.02.03.02 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
