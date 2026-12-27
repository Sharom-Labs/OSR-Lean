module

public import OSR.Core.Calculus
public import OSR.Rubi.Chapter04.Section04_07_09.Lemmas.Provenance
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.7.9, source ordinal 53. -/
def rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:53"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .sin (.var "v")) (.var "p"))) (.pow (.app1 .sin (.var "w")) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .sin (.var "v")) (.app2 .add (.var "p") (.var "q")))))]
  independent := ["p", "q", "u", "v", "w"]
  conditions := [(.eq (.var "w") (.var "v"))]
  priority := 5169
  description := "Rubi 4.17.3.0 4.7.9 #53"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:53", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#53", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.7.9, source ordinal 54. -/
def rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:54"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .cos (.var "v")) (.var "p"))) (.pow (.app1 .cos (.var "w")) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .cos (.var "v")) (.app2 .add (.var "p") (.var "q")))))]
  independent := ["p", "q", "u", "v", "w"]
  conditions := [(.eq (.var "w") (.var "v"))]
  priority := 5170
  description := "Rubi 4.17.3.0 4.7.9 #54"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:54", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#54", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.7.9, source ordinal 59. -/
def rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:59"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .sin (.var "v")) (.var "p"))) (.pow (.app1 .cos (.var "w")) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .sin (.app2 .mul (.int 2) (.var "v"))) (.var "p"))))]
  independent := ["p", "u", "v", "w"]
  conditions := [(.eq (.var "w") (.var "v")), (.int (.var "p"))]
  priority := 5175
  description := "Rubi 4.17.3.0 4.7.9 #59"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:59", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#59", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReduction : CalculusRule where
  id := "integration.rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:79"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f"]
  priority := 5195
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#79", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open Calculus

/-- RUBI 4.7.9, Toolkit.Statements.Helpers.integrationBounds_source rule 69 (OSR legacy ID). -/
def rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:69"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.variableExpression "m")) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.powerExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d")
    (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)))) (Toolkit.variableExpression "n")))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.variableExpression "m")) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "b")) (Toolkit.productExpression
    (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b")) (.app1 .cos (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "d")) (Toolkit.variableExpression "x")))))) (Toolkit.variableExpression
    "n"))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression "b")) (Toolkit.integerExpression 0)), (Condition.int (Toolkit.variableExpression "m")), (.gt (Toolkit.variableExpression "m") (Toolkit.integerExpression 0)), (Condition.int (Toolkit.variableExpression
    "n")), (.gt (Toolkit.integerExpression 0) (Toolkit.variableExpression "n")), (.or (.eq (Toolkit.variableExpression "n") (Toolkit.integerExpression (-1))) (.eq (Toolkit.variableExpression "m") (Toolkit.integerExpression 1))), (.or (.eq (Toolkit.variableExpression "n") (Toolkit.integerExpression (-1)))
    (.eq (Toolkit.variableExpression "n") (Toolkit.integerExpression (-2))))]
  priority := 105045
  description := "RUBI 4.7.9, source rule 69 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:69"
    "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#69" "4.16.1"

/-- RUBI 4.7.9, Toolkit.Statements.Helpers.integrationBounds_source rule 70 (OSR legacy ID). -/
def rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:70"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.variableExpression "m")) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.powerExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d")
    (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)))) (Toolkit.variableExpression "n")))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.variableExpression "m")) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "b")) (Toolkit.productExpression
    (Toolkit.variableExpression "b") (.app1 .cos (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "d")) (Toolkit.variableExpression "x")))))) (Toolkit.variableExpression "n"))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression "b")) (Toolkit.integerExpression 0)), (Condition.int (Toolkit.variableExpression "m")), (.gt (Toolkit.variableExpression "m") (Toolkit.integerExpression 0)), (Condition.int (Toolkit.variableExpression
    "n")), (.gt (Toolkit.integerExpression 0) (Toolkit.variableExpression "n")), (.or (.eq (Toolkit.variableExpression "n") (Toolkit.integerExpression (-1))) (.eq (Toolkit.variableExpression "m") (Toolkit.integerExpression 1))), (.or (.eq (Toolkit.variableExpression "n") (Toolkit.integerExpression (-1)))
    (.eq (Toolkit.variableExpression "n") (Toolkit.integerExpression (-2))))]
  priority := 105046
  description := "RUBI 4.7.9, source rule 70 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:70"
    "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#70" "4.16.1"

end

section
open OSR OSR.Calculus Filter Topology

def Section04_07_09.rubiSourceSection : String := "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions"

/-- `Int[(e + f x)^m (a + b Sin[c + d x] Cos[c + d x])^n, x] :=
Int[(e + f x)^m (a + b Sin[2 c + 2 d x]/2)^n, x]`. -/
def rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting"; legacyId := some s!"{Section04_07_09.rubiSourceSection}:68"
  shape := .antiderivRec; x := "x"
  body := Toolkit.productExpression (.pow (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") Toolkit.variableX)) (Toolkit.variableExpression "m"))
    (.pow (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.sineExpression Toolkit.linearCPlusDTimesX)) (Toolkit.cosineExpression Toolkit.linearCPlusDTimesX))) (Toolkit.variableExpression "n"))
  result := Toolkit.variableExpression "I1"
  integrals := [("I1", Toolkit.productExpression (.pow (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") Toolkit.variableX)) (Toolkit.variableExpression "m"))
    (.pow (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b")
      (Toolkit.sineExpression (Toolkit.sumExpression (Toolkit.productExpression (.int 2) (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (.int 2) (Toolkit.variableExpression "d")) Toolkit.variableX)))) (Toolkit.reciprocalExpression (.int 2)))) (Toolkit.variableExpression "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]; priority := 390
  description := "sin u cos u = sin(2 u)/2 under the integral"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section04_07_09.rubiSourceSection}:68" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#68"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #32 -/
def rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9528
  description := "RUBI 4.7.9 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:32" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#32"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #76 -/
def rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction : CalculusRule where
  id := "integration.rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:76"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 10616
  description := "RUBI 4.7.9 #76"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:76" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#76"

/-- RUBI 4.7.9 #77 -/
def rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy : CalculusRule where
  id := "integration.rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:77"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 10617
  description := "RUBI 4.7.9 #77"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:77" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#77"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #72 -/
def rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:72"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "c"))) (.app1 .cos (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))))) (.int (-1)))))]
  independent := ["b", "c", "d", "e", "f", "g", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0)]
  priority := 11810
  description := "RUBI 4.7.9 #72"
  provenance := Section04_07_09.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:72" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#72"

/-- RUBI 4.7.9 #73 -/
def rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:73"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "c"))) (.app1 .cos (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.app2 .add (.var "a") (.var "c")) (.int 0)]
  priority := 11811
  description := "RUBI 4.7.9 #73"
  provenance := Section04_07_09.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:73" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#73"

/-- RUBI 4.7.9 #74 -/
def rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:74"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "c"))) (.app1 .cos (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))))) (.int (-1)))))]
  independent := ["b", "c", "d", "e", "f", "g", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0)]
  priority := 11812
  description := "RUBI 4.7.9 #74"
  provenance := Section04_07_09.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:74" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#74"

/-- RUBI 4.7.9 #75 -/
def rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "a") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "c"))) (.app1 .cos (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.app2 .add (.var "a") (.var "c")) (.int 0)]
  priority := 11813
  description := "RUBI 4.7.9 #75"
  provenance := Section04_07_09.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:75" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#75"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #49 -/
def rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution : CalculusRule where
  id := "integration.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:49"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19042
  description := "RUBI 4.7.9 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:49" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#49"

/-- RUBI 4.7.9 #48 -/
def rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution : CalculusRule where
  id := "integration.rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:48"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19105
  description := "RUBI 4.7.9 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:48" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#48"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #47 -/
def rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution : CalculusRule where
  id := "integration.rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:47"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19361
  description := "RUBI 4.7.9 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:47" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#47"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.9 #50 -/
def rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution : CalculusRule where
  id := "integration.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:50"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19683
  description := "RUBI 4.7.9 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:50" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#50"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- Rewrite a + b cos^2 + c sin^2 by the double angle -/
def rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "c"))) (.app1 .cos (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.app2 .add (.var "a") (.var "c")) (.int 0)]
  priority := 2410
  description := "Rewrite a + b cos^2 + c sin^2 by the double angle"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:71" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#71"

end

end OSR.Rubi
