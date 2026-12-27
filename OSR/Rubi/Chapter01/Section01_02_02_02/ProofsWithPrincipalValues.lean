module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules032To033AndUnreleasedRule027
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsReductions
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules026To041AndVersion4_16Rules001To005OfXPower
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules032To033AndUnreleasedRule027OfQuarticTrinomialAndXPowerByExpansion
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsUnreleasedRules024To027AndVersion4_16Rules009To015

@[expose] public section

/-!
# Rules of section 01.02.02.02 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
