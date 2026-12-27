module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules029To033AndVersion4_16Rules003To004

@[expose] public section

/-!
# Rules of section 01.02.02.01 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
