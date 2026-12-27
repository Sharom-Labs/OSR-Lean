module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules009To046AndUnreleasedRules045To046
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Integration by parts for exponential–trigonometric products -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The integration-by-parts identity uses no selection tests. -/
def rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests : CalculusRule := { rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts with
  id := "integration.rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m:39"
  conditions := [] }

def rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts.heads

theorem rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests.heads rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests.heads, rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests.heads rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests.heads, rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

/-- The integration-by-parts identity uses no selection tests. -/
def rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests : CalculusRule := { rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts with
  id := "integration.rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m:40"
  conditions := [] }

def rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts.heads

theorem rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests.heads rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests.heads, rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests.heads rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests.heads, rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

/-- The integration-by-parts identity uses no selection tests. -/
def rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests : CalculusRule := { rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts with
  id := "integration.rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:45"
  conditions := [] }

def rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts.heads

theorem rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests.heads rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests.heads, rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

theorem rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests.heads rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByPartsWithoutSelectionTests.heads, rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

/-- The integration-by-parts identity uses no selection tests. -/
def rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests : CalculusRule := { rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts with
  id := "integration.rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:46"
  conditions := [] }

def rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts.heads

theorem rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests.heads rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests.heads, rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

theorem rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests.heads rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByPartsWithoutSelectionTests.heads, rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

end OSR.Rubi
