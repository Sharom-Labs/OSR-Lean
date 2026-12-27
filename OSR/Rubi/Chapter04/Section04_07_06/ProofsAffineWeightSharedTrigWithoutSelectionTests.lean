module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules003To027AndUnreleasedRules026To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SharedIntegrals

@[expose] public section

/-! # Removing selection tests from shared trigonometric integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests : CalculusRule := { rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts with
  id := "integration.rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m:14"
  conditions := [] }

def rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests.heads rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests.heads rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests : CalculusRule := { rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts with
  id := "integration.rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m:15"
  conditions := [] }

def rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests.heads rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests.heads rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests : CalculusRule := { rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts with
  id := "integration.rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m:17"
  conditions := [] }

def rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests.heads rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests.heads rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

end OSR.Rubi
