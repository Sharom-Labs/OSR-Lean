module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules025To052
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules025To052ByExpansion
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared

@[expose] public section

/-!
# Rules of section 01.01.03.02 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1) fun _ h h0 => Or.inl (h.2.resolve_right h0)

theorem rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion_holds_with_principal_values :
    rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
