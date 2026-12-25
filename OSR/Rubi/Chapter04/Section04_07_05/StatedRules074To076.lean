module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.5 Inert trig functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.5 #8 -/
def rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n"))))]
  independent := ["a", "c", "d", "p", "b", "q", "n"]
  conditions := [.int (.var "n")]
  priority := 205628
  description := "RUBI 4.7.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:8" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#8"

/-- The heads `rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #9 -/
def rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "q")))) (.app2 .mul (.var "c") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "r")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.app2 .mul (.var "c") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n"))))]
  independent := ["a", "d", "e", "p", "b", "q", "c", "r", "n"]
  conditions := [.int (.var "n")]
  priority := 205629
  description := "RUBI 4.7.5 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:9" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#9"

/-- The heads `rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #10 -/
def rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "p")))) (.app2 .mul (.var "c") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "q")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .mul (.int (-1)) (.var "p"))))) (.app2 .mul (.var "c") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n"))))]
  independent := ["a", "b", "d", "e", "p", "c", "q", "n"]
  conditions := [.int (.var "n")]
  priority := 205630
  description := "RUBI 4.7.5 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:10" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#10"

/-- The heads `rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
