module

public import OSR.Core.Calculus
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReduction : CalculusRule where
  id := "integration.rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:80"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f"]
  priority := 6261
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#80", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReduction : CalculusRule where
  id := "integration.rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:81"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f"]
  priority := 6262
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#81", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open Calculus

/-- RUBI 6.7.9, source rule 71 (OSR legacy ID) -/
def rubi06_07_09Rule073XPowerTimesPowerOfQuadraticBinomialInSinhRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule073XPowerTimesPowerOfQuadraticBinomialInSinhRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "b"))) (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")))))) (.var "n"))))]
  independent := ["m", "a", "b", "c", "d", "n"]
  priority := 106106
  description := "RUBI 6.7.9, source rule 71 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:71"
    "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#71" "4.16.1"

/-- RUBI 6.7.9, source rule 72 (OSR legacy ID) -/
def rubi06_07_09Rule074XPowerTimesPowerOfQuadraticBinomialInCoshRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule074XPowerTimesPowerOfQuadraticBinomialInCoshRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:72"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")))))) (.var "n"))))]
  independent := ["m", "a", "b", "c", "d", "n"]
  priority := 106107
  description := "RUBI 6.7.9, source rule 72 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:72"
    "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#72" "4.16.1"

/-- RUBI 6.7.9, source rule 74 (OSR legacy ID) -/
def rubi06_07_09Rule076LinearPowerTimesSechSquaredOverQuadraticBinomialInTanhRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule076LinearPowerTimesSechSquaredOverQuadraticBinomialInTanhRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:74"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.app1 .tanh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .add (.var "b") (.var "c")) (.app1 .cosh (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "d", "e", "b", "c"]
  priority := 106109
  description := "RUBI 6.7.9, source rule 74 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:74"
    "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#74" "4.16.1"

/-- RUBI 6.7.9, source rule 77 (OSR legacy ID) -/
def rubi06_07_09Rule079LinearPowerTimesCschSquaredOverSumOfCothAndCschRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule079LinearPowerTimesCschSquaredOverSumOfCothAndCschRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:77"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app1 .coth (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "a") (.pow (.app1 .csch (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .add (.var "b") (.var "c")) (.app1 .cosh (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "d", "e", "c", "b", "a"]
  priority := 106112
  description := "RUBI 6.7.9, source rule 77 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:77"
    "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#77" "4.16.1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.9 #78 -/
def rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy : CalculusRule where
  id := "integration.rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9919
  description := "RUBI 6.7.9 #78"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:78" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#78"

/-- RUBI 6.7.9 #79 -/
def rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy : CalculusRule where
  id := "integration.rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:79"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9920
  description := "RUBI 6.7.9 #79"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:79" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#79"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section06_07_09.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- RUBI 6.7.9 #70 -/
def rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.int 2) (.int (-1))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 11803
  description := "RUBI 6.7.9 #70"
  provenance := Section06_07_09.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:70" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#70"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.9 #86 -/
def rubi06_07_09Rule088TwoSechsExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule088TwoSechsExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:86"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .csch (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app1 .csch (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    ("I2", (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app1 .sinh (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1))))) (.int 0)]
  priority := 11849
  description := "RUBI 6.7.9 #86"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:86" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#86"

/-- RUBI 6.7.9 #87 -/
def rubi06_07_09Rule089TwoCschsExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule089TwoCschsExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:87"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app1 .csch (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .csch (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1)))))) (.var "I2")))
  integrals := [("I1", (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    ("I2", (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app1 .sinh (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1))))) (.int 0)]
  priority := 11850
  description := "RUBI 6.7.9 #87"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:87" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#87"

/-- RUBI 6.7.9 #88 -/
def rubi06_07_09Rule090TwoTanhsReduction : CalculusRule where
  id := "integration.rubi06_07_09Rule090TwoTanhsReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:88"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.app1 .cosh (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1)))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 11851
  description := "RUBI 6.7.9 #88"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:88" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#88"

/-- RUBI 6.7.9 #89 -/
def rubi06_07_09Rule091TwoCothsReduction : CalculusRule where
  id := "integration.rubi06_07_09Rule091TwoCothsReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 11852
  description := "RUBI 6.7.9 #89"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:89" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#89"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.9 #73 -/
def rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:73"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .add (.var "b") (.var "c")) (.app1 .cosh (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.app2 .add (.var "a") (.var "c")) (.int 0)]
  priority := 11876
  description := "RUBI 6.7.9 #73"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:73" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#73"

/-- RUBI 6.7.9 #75 -/
def rubi06_07_09Rule077LinearPowerTimesSechSquaredOverSumOfSechAndTanhRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule077LinearPowerTimesSechSquaredOverSumOfSechAndTanhRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app1 .sech (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app1 .tanh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .add (.var "b") (.var "c")) (.app1 .cosh (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "d", "e", "b", "a", "c"]
  priority := 11877
  description := "RUBI 6.7.9 #75"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:75" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#75"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.9 #76 -/
def rubi06_07_09Rule078LinearPowerTimesCschSquaredOverQuadraticBinomialInCothRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule078LinearPowerTimesCschSquaredOverQuadraticBinomialInCothRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:76"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app1 .coth (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .add (.var "b") (.var "c")) (.app1 .cosh (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "d", "e", "c", "b"]
  priority := 11911
  description := "RUBI 6.7.9 #76"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:76" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#76"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.9 #91 -/
def rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:91"
  shape := .antiderivRec; x := "x"
  body := (.app1 .sinh (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2))))),
    ("I2", (.app1 .exp (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)))))]
  independent := ["a", "b", "c", "d", "n"]
  priority := 12050
  description := "RUBI 6.7.9 #91"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:91" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#91"

/-- RUBI 6.7.9 #92 -/
def rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:92"
  shape := .antiderivRec; x := "x"
  body := (.app1 .cosh (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2))))),
    ("I2", (.app1 .exp (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)))))]
  independent := ["a", "b", "c", "d", "n"]
  priority := 12051
  description := "RUBI 6.7.9 #92"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:92" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#92"

/-- RUBI 6.7.9 #93 -/
def rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:93"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sinh (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  priority := 12052
  description := "RUBI 6.7.9 #93"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:93" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#93"

/-- RUBI 6.7.9 #94 -/
def rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:94"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cosh (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  priority := 12053
  description := "RUBI 6.7.9 #94"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:94" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#94"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.9 #52 -/
def rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution : CalculusRule where
  id := "integration.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:52"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["e", "a", "b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19626
  description := "RUBI 6.7.9 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:52" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#52"

/-- RUBI 6.7.9 #51 -/
def rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution : CalculusRule where
  id := "integration.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:51"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["e", "a", "b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19690
  description := "RUBI 6.7.9 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:51" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#51"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 6.7.9 #80 -/
def rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:80"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .rat (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206974
  description := "RUBI 6.7.9 #80"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:80" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#80"

/-- RUBI 6.7.9 #81 -/
def rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:81"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .rat (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206975
  description := "RUBI 6.7.9 #81"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:81" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#81"

end

end OSR.Rubi
