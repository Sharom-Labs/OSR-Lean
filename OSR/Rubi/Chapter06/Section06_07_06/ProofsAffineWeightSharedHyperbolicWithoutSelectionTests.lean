module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules003To027AndUnreleasedRules026To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SharedIntegrals

@[expose] public section

/-! # Removing selection tests from shared hyperbolic integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests : CalculusRule := { rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts with
  id := "integration.rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests"
  conditions := [] }

def rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests.heads rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests.heads rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests : CalculusRule := { rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts with
  id := "integration.rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests"
  conditions := [] }

def rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests.heads rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests.heads rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests : CalculusRule := { rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts with
  id := "integration.rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests"
  conditions := [] }

def rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests.heads rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests.heads rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests : CalculusRule := { rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts with
  id := "integration.rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests"
  conditions := [] }

def rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests.heads rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests.heads rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩


/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests : CalculusRule := { rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts with
  id := "integration.rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests"
  conditions := [] }

def rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests.heads rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests.heads rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩


/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests : CalculusRule := { rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts with
  id := "integration.rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests"
  conditions := [] }

def rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests.heads rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests.heads rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

end OSR.Rubi
