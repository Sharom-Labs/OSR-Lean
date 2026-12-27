module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules037To044AndUnreleasedRules043To044
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SharedIntegrals

@[expose] public section

/-! # Removing selection tests from shared hyperbolic integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests : CalculusRule := { rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByParts with
  id := "integration.rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests"
  conditions := [] }

def rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests.heads rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests.heads rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests : CalculusRule := { rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByParts with
  id := "integration.rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests"
  conditions := [] }

def rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests.heads rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests.heads rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests : CalculusRule := { rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByParts with
  id := "integration.rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests"
  conditions := [] }

def rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests.heads rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

theorem rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests.heads rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

/-- Integration by parts with both subintegrals interpreted on their common domain. -/
def rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests : CalculusRule := { rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByParts with
  id := "integration.rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests"
  conditions := [] }

def rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests.heads rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

theorem rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests.heads rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

end OSR.Rubi
