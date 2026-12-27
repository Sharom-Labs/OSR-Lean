module

public import Mathlib.Data.Real.Basic
public import OSR.Toolkit.RubiProvenance
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules041To050OfXPowerAndBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules025To052
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules025To052ByExpansion

@[expose] public section

/-!
# Rules of section 1.1.3.2 with principal values, from the laws near a point

The proofs from the laws near a point hold for the turned branch too (`InterpretationLawsNearPoint.turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E _ δ h0 h1 => rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLawsNearPoint.turned E h0 h1)

theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_with_principal_values :
    rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E _ δ h0 h1 => rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_of_laws (InterpretationLawsNearPoint.turned E h0 h1)

end OSR.Rubi
