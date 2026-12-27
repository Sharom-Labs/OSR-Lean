module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRules001To041
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031
import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules032To041

@[expose] public section

/-!
# Rules of section 01.02.01.04 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_with_principal_values :
    rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_with_principal_values :
    rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_with_principal_values :
    rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_with_principal_values :
    rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_with_principal_values :
    rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_with_principal_values :
    rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
