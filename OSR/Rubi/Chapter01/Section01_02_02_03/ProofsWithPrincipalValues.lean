module

public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsQuarticScaleExpansions
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules026To112AndUnreleasedRule095OfQuadraticBinomialPowerByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsUnreleasedRules093To095OfProductOfQuadraticBinomialAndSqrtQuarticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRule016AndUnreleasedRule095
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules015To081AndUnreleasedRule094
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules077To087OfOneOverProductOfQuadraticBinomialAndSqrtQuartic
public import OSR.Toolkit.WrittenReciprocalCharts
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsReductions
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRule016AndUnreleasedRule095ByExpansion
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules001To025OfQuadraticBinomialByExpansion
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules015To081AndUnreleasedRule094ByExpansion
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules026To050OfQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules051To060WithPowersOfQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules081To098ByExpansion
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Rules of section 01.02.02.03 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_complex :
    rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion_holds_complex :
    rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion_holds_complex :
    rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion_holds_complex :
    rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_complex :
    rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_complex :
    rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_complex :
    rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_complex :
    rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_complex :
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_complex :
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex :
    rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex :
    rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_complex :
    rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_complex :
    rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_complex :
    rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_complex :
    rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:69"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "q"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

section WrittenReciprocalSelectors

open OSR.Toolkit.WrittenReciprocalCharts
open scoped OSR.Toolkit.WrittenReciprocalCharts
open OSR.Toolkit.AffineDegreeDropReciprocal (discriminant hasDiscriminant)

local notation "v" => Expr.var
local notation "z" => Expr.int
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local notation "sqₑ" => fun u => Expr.pow u (z 2)

/-- The nested-root result on the published source selectors. -/
def rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion with
    id := rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion.id ++ "AsPrinted"
    conditions := [hasDiscriminant, .ne (v "c" *ₑ sqₑ (v "d") +ₑ z (-1) *ₑ v "b" *ₑ v "d" *ₑ v "e" +ₑ v "a" *ₑ sqₑ (v "e")) (z 0),
      .gt (z 0) discriminant] }

private theorem sample_3 : (CoverageReading.complex .none).SourceAt rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted degreeDropWitness 1 := by
  constructor
  · intro test ht
    simp only [rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> read_written_reciprocal_quartic [and_true]
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  · filter_upwards [quadratic_source_near] with t ht
    read_written_reciprocal_quartic [rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion, ht]

/-- The result's nested roots are undefined at a locally regular quadratic source. -/
theorem rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted) rfl ?_
    degreeDropWitness 1 sample_3.1 sample_3.2 ?_
  · intro i hi
    simp [rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro Φ
    read_written_reciprocal_quartic [rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion]

def rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionByCompletingSquare : CalculusRule :=
  chart rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted "integration.rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionByCompletingSquare" quadraticWeight true

theorem rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionByCompletingSquare_holds_complex :
    rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionByCompletingSquare.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    CompletedSquareReciprocal.quartic_reduction (InterpretationLaws.turned_of_pos _ h0 h1) quadraticWeight

def rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionByDegreeDrop : CalculusRule :=
  chart rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted "integration.rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionByDegreeDrop" quadraticWeight false

theorem rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionByDegreeDrop_holds_complex :
    rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionByDegreeDrop.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    AffineDegreeDropReciprocal.lower (InterpretationLaws.turned_of_pos _ h0 h1)
      quadraticWeight CompletedSquareReciprocal.quarticY CompletedSquareReciprocal.quarticY₂

theorem rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionByCompletingSquare, rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionByDegreeDrop] .complex :=
  covers (by simp [rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted]) rfl (fun _ _ h => h) ⟨rfl, rfl⟩ sample_3

/-- The published negative product supplies the extra square-root condition. -/
def rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion with
    id := rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion.id ++ "AsPrinted"
    conditions := [.eq (v "c" *ₑ sqₑ (v "d") +ₑ (z (-1) *ₑ v "a" *ₑ sqₑ (v "e"))) (z 0),
      .gt (z 0) (v "d" *ₑ v "e")] }

/-- The written quartic expansion holds on the complex principal-value source. -/
theorem rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansionAsPrinted_holds_complex :
    rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine reduction_under_written_tests (r := rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion)
    (cs := rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansionAsPrinted.conditions)
    rfl (fun env hs cond hm => ?_) rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion_holds_complex
  simp only [rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · apply root_guard_of_product env "d" "e" (-2) (by norm_num)
    have hn := hs (.gt (z 0) (v "d" *ₑ v "e")) (by simp [rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansionAsPrinted])
    simpa only [evalWithPowers, Int.cast_zero] using hn.2.2
  · exact hs _ (by simp [rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansionAsPrinted])

end WrittenReciprocalSelectors

end OSR.Rubi
