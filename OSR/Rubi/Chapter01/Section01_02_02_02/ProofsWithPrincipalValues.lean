module

public import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Toolkit.BranchCutShapes
public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsReductions
public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules026To041AndVersion4_16Rules001To005OfXPower
public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules032To033AndUnreleasedRule027OfQuarticTrinomialAndXPowerByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsUnreleasedRules024To027AndVersion4_16Rules009To015

@[expose] public section

/-!
# Rules of section 01.02.02.02 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansion_holds_with_principal_values :
    rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
