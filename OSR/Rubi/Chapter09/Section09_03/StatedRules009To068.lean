module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting : CalculusRule where
  id := "integration.rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:9 Miscellaneous/9.3 Miscellaneous integration rules.m:51"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (2))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (2)))))) (.pow (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "m")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 7358
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "9 Miscellaneous/9.3 Miscellaneous integration rules.m#51", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 9.3 #10 -/
def rubi09_03Rule009FunctionUnevaluated : CalculusRule where
  id := "integration.rubi09_03Rule009FunctionUnevaluated"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:10"
  shape := .antiderivRec; x := "x"
  body := (.var "u")
  result := (.var "I1")
  integrals := [("I1", (.var "u"))]
  independent := ["u"]
  priority := 208147
  description := "RUBI 9.3 #10"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:10" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#10"

/-- RUBI 9.4 #5 -/
def rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting : CalculusRule where
  id := "integration.rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.var "m")))
  result := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["u", "e", "a", "b", "n", "f", "c", "d", "m"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208148
  description := "RUBI 9.4 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:5" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#5"

/-- RUBI 9.4 #6 -/
def rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting : CalculusRule where
  id := "integration.rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.var "m")))
  result := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .mul (.var "m") (.var "n")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["u", "e", "a", "b", "n", "f", "c", "d", "m"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208149
  description := "RUBI 9.4 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:6" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#6"

/-- RUBI 9.4 #18 -/
def rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansion : CalculusRule where
  id := "integration.rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansion"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "v") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "v")) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int (-1))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "v") (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "v"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208196
  description := "RUBI 9.4 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:18" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#18"

/-- RUBI 9.4 #22 -/
def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.pow (.var "x") (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .mul (.var "m") (.var "p")))))]
  independent := ["u", "a", "b", "m", "p", "c", "d", "n", "q"]
  conditions := [.eq (.app2 .add (.var "a") (.var "d")) (.int 0),
    .eq (.app2 .add (.var "b") (.var "c")) (.int 0),
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.var "p") (.var "q")) (.int 0)]
  priority := 208202
  description := "RUBI 9.4 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:22" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#22"

/-- RUBI 9.4 #23 -/
def rubi09_03Rule066FunctionTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi09_03Rule066FunctionTimesTrinomialPowerRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int 2)) (.pow (.app2 .mul (.pow (.app2 .mul (.int 4) (.var "c")) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["u", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208203
  description := "RUBI 9.4 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:23" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#23"

/-- RUBI 9.3 #1 -/
def rubi09_03Rule068FunctionUnevaluated : CalculusRule where
  id := "integration.rubi09_03Rule068FunctionUnevaluated"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:1"
  shape := .antiderivRec; x := "x"
  body := (.var "u")
  result := (.var "I1")
  integrals := [("I1", (.var "u"))]
  independent := ["u"]
  priority := 208205
  description := "RUBI 9.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:1" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#1"

end

end OSR.Rubi
