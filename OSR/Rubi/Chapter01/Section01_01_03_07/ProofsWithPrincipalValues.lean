module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRule036
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRule036QuadraticBinomialOverSqrtBinomialExpansion

@[expose] public section

/-!
# Rules of section 01.01.03.07 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
