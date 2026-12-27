module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRule009AndUnreleasedRule057
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsIntegrandIdentities

@[expose] public section

/-!
# Rules of section 04.03.02.01 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion_holds_with_principal_values :
    rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion_holds_with_principal_values :
    rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
