module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.ProofsRules029To036
public import OSR.Rubi.Chapter02.Section02_03.ProofsRules051To077
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
public import OSR.Rubi.Chapter02.Section02_03.StatedRules072To097
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter02.Section02_03.ProofsRule063AndVersion4_16Rules004To030OfPolynomial
import OSR.Rubi.Chapter02.Section02_03.ProofsRules002To080AndVersion4_16Rules002To003OfPolynomial
import OSR.Rubi.Chapter02.Section02_03.ProofsRules052To075AndUnreleasedRule094OfXPowerAndPowerOfLinearInExpOfFunctionByParts
import OSR.Rubi.Chapter02.Section02_03.ProofsRules072To097OfLinearInExpAndLinearPowerByExpansion

@[expose] public section

/-!
# Rules of section 02.03 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi02_03Rule003PolynomialTimesExpRewriting_holds_complex :
    rubi02_03Rule003PolynomialTimesExpRewriting.HoldsForAllExponentsWithHeads rubi02_03Rule003PolynomialTimesExpRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi02_03Rule003PolynomialTimesExpRewriting_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi02_03Rule003PolynomialTimesExpRewriting_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting_holds_complex :
    rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.HoldsForAllExponentsWithHeads rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_complex :
    rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_of_laws _ _ (PowerDerivativeLaws.turned _ δ)

theorem rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting_holds_complex :
    rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.HoldsForAllExponentsWithHeads rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate_holds_complex :
    rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients_holds_complex :
    rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate_holds_complex :
    rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients_holds_complex :
    rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate_holds_complex :
    rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts_holds_complex :
    rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.HoldsForAllExponentsWithHeads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)

theorem rubi02_03Version4_16Rule003PolynomialTimesExpRewriting_holds_complex :
    rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi02_03Version4_16Rule003PolynomialTimesExpRewriting_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi02_03Version4_16Rule003PolynomialTimesExpRewriting_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated_holds_complex :
    rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

end OSR.Rubi
