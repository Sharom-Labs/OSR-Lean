module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRule041
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansion

@[expose] public section

/-!
# Rules of section 01.01.03.03 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
