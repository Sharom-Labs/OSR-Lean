module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.ProofsIntegralCrossTermsOfLogSquares
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To066AndVersion4_16Rules002To005WithExplicitExpansions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003 -- shake: keep
public import OSR.Rubi.Chapter02.Section02_03.StatedRules010To081
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030 -- shake: keep
public import OSR.Rubi.Chapter02.Section02_03.StatedRules032To097AndVersion4_16Rules028To030WithFunctionsInPlaceOfConstants
public import OSR.Rubi.Chapter02.Section02_03.StatedRules058To068
public import OSR.Rubi.Chapter02.Section02_03.StatedRules072To097
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter02.Section02_03.ProofsRule058ExpTimesPowerOfLinearInExpClosedForm
import OSR.Rubi.Chapter02.Section02_03.ProofsRule063AndVersion4_16Rules004To030OfPolynomial
import OSR.Rubi.Chapter02.Section02_03.ProofsRules002To066AndVersion4_16Rules002To005WithExplicitExpansions
import OSR.Rubi.Chapter02.Section02_03.ProofsRules002To080AndVersion4_16Rules002To003OfPolynomial
import OSR.Rubi.Chapter02.Section02_03.ProofsRules011To081InClosedForm
import OSR.Rubi.Chapter02.Section02_03.ProofsRules026To028OfLinearPowerByReduction
import OSR.Rubi.Chapter02.Section02_03.ProofsRules029To036
import OSR.Rubi.Chapter02.Section02_03.ProofsRules032To097AndVersion4_16Rules028To030WithFunctionsInPlaceOfConstants
import OSR.Rubi.Chapter02.Section02_03.ProofsRules059To091AndUnreleasedRule107OfExpOfSquareOfLinearInLogOfLinearPowerByRewriting
import OSR.Rubi.Chapter02.Section02_03.ProofsRules067To068OfTwoExpsAndPowerOfLinearInExpInClosedFormPart2
import OSR.Rubi.Chapter02.Section02_03.ProofsRules072To097OfLinearInExpAndLinearPowerByExpansion
import OSR.Rubi.Chapter02.Section02_03.ProofsRules078To102
import OSR.Rubi.Chapter02.Section02_03.ProofsVaryingExponent
import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Rules of section 2.3 with principal values, for every base of the exponentials

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  A base `F` with the weight `k e` becomes `F ^ exp(-δ k)`, which is off the cut
also for a negative number `F`, and a coefficient `f` in its exponents with the weight `k i` becomes `exp(δ k) f`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_03Rule002PolynomialTimesExpUnevaluated_holds_with_principal_values :
    rubi02_03Rule002PolynomialTimesExpUnevaluated.HoldsWithPrincipalValuesWithHeads rubi02_03Rule002PolynomialTimesExpUnevaluated.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("F", [(["#e"], 1)]), ("v0", [(["#i"], 1)]), ("v1", [(["#i"], 1)])]
    rubi02_03Rule002PolynomialTimesExpUnevaluated_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule002PolynomialTimesExpUnevaluatedCorrected_holds_with_principal_values :
    rubi02_03Rule002PolynomialTimesExpUnevaluatedCorrected.HoldsWithPrincipalValuesWithHeads rubi02_03Rule002PolynomialTimesExpUnevaluatedCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k"]
    [("F", [(["#e"], 1)]), ("v0", [(["#i"], 1)]), ("v1", [(["#i"], 1)])]
    rubi02_03Rule002PolynomialTimesExpUnevaluatedCorrected_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule003PolynomialTimesExpRewritingCorrected_holds_with_principal_values :
    rubi02_03Rule003PolynomialTimesExpRewritingCorrected.HoldsWithPrincipalValuesWithHeads rubi02_03Rule003PolynomialTimesExpRewritingCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k"]
    [("F", [(["#e"], 1)]), ("v0", [(["#i"], 1)]), ("v1", [(["#i"], 1)])]
    rubi02_03Rule003PolynomialTimesExpRewritingCorrected_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated_holds_with_principal_values :
    rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated.HoldsWithPrincipalValuesWithHeads rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m"]
    [("F", [(["#e"], 1)]), ("v0", [(["#i"], 1)]), ("v1", [(["#i"], 1)])]
    rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluatedCorrected_holds_with_principal_values :
    rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluatedCorrected.HoldsWithPrincipalValuesWithHeads rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluatedCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "m"]
    [("F", [(["#e"], 1)]), ("v0", [(["#i"], 1)]), ("v1", [(["#i"], 1)])]
    rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluatedCorrected_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewritingCorrected_holds_with_principal_values :
    rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewritingCorrected.HoldsWithPrincipalValuesWithHeads rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewritingCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "m"]
    [("F", [(["#e"], 1)]), ("v0", [(["#i"], 1)]), ("v1", [(["#i"], 1)])]
    rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewritingCorrected_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate_holds_with_principal_values :
    rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate.HoldsWithPrincipalValuesWithHeads rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["c", "d", "m", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_with_principal_values :
    rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["c", "d", "m"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_complex (by decide)

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_with_principal_values :
    rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["c", "d", "m"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_complex (by decide)

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy_holds_with_principal_values :
    rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["c", "d", "m"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy_holds_complex (by decide)

theorem rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion_holds_with_principal_values :
    rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["c", "d"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion_holds_complex (by decide)

theorem rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated_holds_with_principal_values :
    rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated.HoldsWithPrincipalValuesWithHeads rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables_holds_with_principal_values :
    rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables.HoldsWithPrincipalValuesWithHeads rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n", "v", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate_holds_with_principal_values :
    rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.HoldsWithPrincipalValuesWithHeads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["e", "h", "p"]
    [("F", [(["#e"], 1)]), ("G", [(["#e"], 1)]), ("c", [(["#i"], 1)]), ("d", [(["#i"], 1)]), ("f", [(["#i"], 1)]), ("g", [(["#i"], 1)])]
    rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables_holds_with_principal_values :
    rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables.HoldsWithPrincipalValuesWithHeads rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p", "u", "u0", "u1", "v", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("G", [(["#e"], 1)]), ("e", [(["#i"], 1)]), ("h", [(["#i"], 1)])]
    rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm_holds_with_principal_values :
    rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm.HoldsWithPrincipalValuesWithHeads rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["e", "h", "p", "t"]
    [("F", [(["#e"], 1)]), ("G", [(["#e"], 1)]), ("H", [(["#e"], 1)]), ("c", [(["#i"], 1)]), ("d", [(["#i"], 1)]), ("f", [(["#i"], 1)]), ("g", [(["#i"], 1)]), ("r", [(["#i"], 1)]), ("s", [(["#i"], 1)])]
    rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables_holds_with_principal_values :
    rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables.HoldsWithPrincipalValuesWithHeads rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p", "u", "u0", "u1", "v", "v0", "v1", "w", "w0", "w1"]
    [("F", [(["#e"], 1)]), ("G", [(["#e"], 1)]), ("H", [(["#e"], 1)]), ("e", [(["#i"], 1)]), ("h", [(["#i"], 1)]), ("t", [(["#i"], 1)])]
    rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients_holds_with_principal_values :
    rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["m"]
    [("F", [(["#e"], 1)]), ("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)]), ("u0", [(["#i"], 1)]), ("u1", [(["#i"], 1)])]
    rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients_holds_complex (by decide)

theorem rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting_holds_with_principal_values :
    rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.HoldsWithPrincipalValuesWithHeads rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["d", "e", "m", "n"]
    [("F", [(["#e"], 1)]), ("g", [(["#i"], 1)])]
    rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting_holds_with_principal_values :
    rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.HoldsWithPrincipalValuesWithHeads rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["d", "e", "m", "n"]
    [("F", [(["#e"], 1)]), ("g", [(["#i"], 1)])]
    rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormNondegenerate_holds_with_principal_values :
    rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormNondegenerate.HoldsWithPrincipalValuesWithHeads rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormNondegenerate_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_with_principal_values :
    rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["c", "d", "e", "f", "m", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex (by decide)

theorem rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting_holds_with_principal_values :
    rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting.HoldsWithPrincipalValuesWithHeads rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["c", "d", "e", "f", "n"]
    [("F", [(["#e"], 2)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting_holds_complex (by decide) (.inr fun _ => branchCutsAreThin_of_moves (by decide)) (.inl rfl)

theorem rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut_holds_with_principal_values :
    rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.HoldsWithPrincipalValuesWithHeads rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["c", "d", "e", "f", "n"]
    [("F", [(["#e"], 2)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution_holds_with_principal_values :
    rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_rotated ["c", "d", "e", "f", "m", "n"]
    [("F", [(["#e"], 2)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution_holds_complex (by decide)

theorem rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting_holds_with_principal_values :
    rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.HoldsWithPrincipalValuesWithHeads rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "m", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("c", [(["#i"], 1)])]
    rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting_holds_complex (by decide) (.inr fun _ => branchCutsAreThin_of_moves (by decide)) (.inl rfl)

theorem rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated_holds_with_principal_values :
    rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated.HoldsWithPrincipalValuesWithHeads rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["v0", "v1"]
    [("F", [(["#e"], 1)]), ("c", [(["#i"], 1)])]
    rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluatedCorrected_holds_with_principal_values :
    rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluatedCorrected.HoldsWithPrincipalValuesWithHeads rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluatedCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("c", [(["#i"], 1)])]
    rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluatedCorrected_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Version4_16Rule003PolynomialTimesExpRewritingCorrected_holds_with_principal_values :
    rubi02_03Version4_16Rule003PolynomialTimesExpRewritingCorrected.HoldsWithPrincipalValuesWithHeads rubi02_03Version4_16Rule003PolynomialTimesExpRewritingCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("c", [(["#i"], 1)])]
    rubi02_03Version4_16Rule003PolynomialTimesExpRewritingCorrected_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated_holds_with_principal_values :
    rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated.HoldsWithPrincipalValuesWithHeads rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("c", [(["#i"], 1)])]
    rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluatedCorrected_holds_with_principal_values :
    rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluatedCorrected.HoldsWithPrincipalValuesWithHeads rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluatedCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "m", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("c", [(["#i"], 1)])]
    rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluatedCorrected_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting_holds_with_principal_values :
    rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting.HoldsWithPrincipalValuesWithHeads rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["m", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("c", [(["#i"], 1)])]
    rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewritingCorrected_holds_with_principal_values :
    rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewritingCorrected.HoldsWithPrincipalValuesWithHeads rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewritingCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "m", "v0", "v1"]
    [("F", [(["#e"], 1)]), ("c", [(["#i"], 1)])]
    rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewritingCorrected_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
