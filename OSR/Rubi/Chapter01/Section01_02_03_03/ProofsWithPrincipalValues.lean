module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRule032
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules024To033
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRule032BinomialPowerOverTrinomialExpansion
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules018To022OfBinomialByExpansion
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules024To033OfBinomialByExpansion

@[expose] public section

/-!
# Rules of section 01.02.03.03 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_with_principal_values :
    rubi01_02_03_03Rule021BinomialOverBinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_03_03Rule024BinomialOverTrinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_03_03Rule024BinomialOverTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
