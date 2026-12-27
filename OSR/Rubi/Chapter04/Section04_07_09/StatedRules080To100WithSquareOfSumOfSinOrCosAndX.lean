module

public import OSR.Core.Calculus
public import OSR.Rubi.Chapter04.Section04_07_09.Lemmas.Provenance
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.7.9, source ordinal 92. -/
def rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:92"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.var "v")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.var "v")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.var "v"))) (.app2 .mul (.var "b") (.app1 .sin (.var "v")))) (.var "n")))]
  independent := ["a", "b", "m", "n", "v"]
  conditions := [(.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), (.eq (.app2 .add (.var "m") (.var "n")) (.int 0))]
  priority := 5208
  description := "Rubi 4.17.3.0 4.7.9 #92"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:92", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#92", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.7.9, source ordinal 93. -/
def rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:93"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.var "v")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.var "v")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.var "v"))) (.app2 .mul (.var "a") (.app1 .sin (.var "v")))) (.var "n")))]
  independent := ["a", "b", "m", "n", "v"]
  conditions := [(.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), (.eq (.app2 .add (.var "m") (.var "n")) (.int 0))]
  priority := 5209
  description := "Rubi 4.17.3.0 4.7.9 #93"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:93", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#93", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.7.9, source ordinal 100. -/
def rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:100"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.var "v"))) (.app2 .mul (.var "b") (.app1 .sin (.var "v")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "v")))) (.var "n"))))]
  independent := ["a", "b", "n", "u", "v"]
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 5216
  description := "Rubi 4.17.3.0 4.7.9 #100"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:100", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#100", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction : CalculusRule where
  id := "integration.rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:85"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x"))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.pow (.var "d") (.int (2))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int (0)), .eq (.var "m") (.app2 .add (.int (2)) (.app2 .mul (.int (-1)) (.var "n"))),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 5201
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#85", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #85 -/
def rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction : CalculusRule where
  id := "integration.rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:85"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app1 .sec (.app2 .mul (.var "a") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .sec (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app1 .sec (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int 0),
    .eq (.var "m") (.app2 .add (.var "n") (.int 2)),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9529
  description := "RUBI 4.7.9 #85"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:85" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#85"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #86 -/
def rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:86"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "m")) (.pow (.var "c") (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "p")) (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.int 2) (.var "m")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 10618
  description := "RUBI 4.7.9 #86"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:86" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#86"

/-- RUBI 4.7.9 #87 -/
def rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:87"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "m")) (.pow (.var "c") (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "p")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.int 2) (.var "m")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 10619
  description := "RUBI 4.7.9 #87"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:87" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#87"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction : CalculusRule where
  id := "integration.rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:79"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 4100
  description := "RUBI 4.7.9 #79"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:79" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#79"

def rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedForm : CalculusRule where
  id := "integration.rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:81"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "x")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))))
  independent := ["a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 4110
  description := "RUBI 4.7.9 #81"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:81" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#81"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #96 -/
def rubi04_07_09Rule098TwoTansReduction : CalculusRule where
  id := "integration.rubi04_07_09Rule098TwoTansReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:96"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app1 .cos (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1)))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 11853
  description := "RUBI 4.7.9 #96"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:96" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#96"

/-- RUBI 4.7.9 #97 -/
def rubi04_07_09Rule099TwoCotsReduction : CalculusRule where
  id := "integration.rubi04_07_09Rule099TwoCotsReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:97"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 11854
  description := "RUBI 4.7.9 #97"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:97" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#97"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #94 -/
def rubi04_07_09Rule096TwoSecsExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule096TwoSecsExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:94"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app1 .csc (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    ("I2", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 11855
  description := "RUBI 4.7.9 #94"
  provenance := Section04_07_09.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:94" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#94"

/-- RUBI 4.7.9 #95 -/
def rubi04_07_09Rule097TwoCscsExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule097TwoCscsExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:95"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app1 .csc (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1)))))) (.var "I2")))
  integrals := [("I1", (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    ("I2", (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 11856
  description := "RUBI 4.7.9 #95"
  provenance := Section04_07_09.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:95" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#95"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #83 -/
def rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy : CalculusRule where
  id := "integration.rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int 0),
    .eq (.var "m") (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.var "n"))),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 11926
  description := "RUBI 4.7.9 #83"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:83" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#83"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #78 -/
def rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction : CalculusRule where
  id := "integration.rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3800
  description := "RUBI 4.7.9 #78"
  provenance := Section04_07_09.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:78" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#78"

/-- RUBI 4.7.9 #82 -/
def rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction : CalculusRule where
  id := "integration.rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:82"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
    .eq (.var "m") (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.var "n"))),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3810
  description := "RUBI 4.7.9 #82"
  provenance := Section04_07_09.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:82" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#82"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ sin² u/(c sin u + d x cos u)² in closed form when a c + d = 0 -/
def rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm : CalculusRule where
  id := "integration.rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:80"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.var "x")) (.int (-1)))) (.app2 .mul (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "x")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))))
  independent := ["a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0)]
  priority := 4210
  description := "∫ sin² u/(c sin u + d x cos u)² in closed form when a c + d = 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:80" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#80"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.9 #84 -/
def rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction : CalculusRule where
  id := "integration.rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:84"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app1 .csc (.app2 .mul (.var "a") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .csc (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app1 .csc (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["b", "m", "a", "n", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
    .eq (.var "m") (.app2 .add (.var "n") (.int 2)),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 205857
  description := "RUBI 4.7.9 #84"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:84" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#84"

end

end OSR.Rubi
