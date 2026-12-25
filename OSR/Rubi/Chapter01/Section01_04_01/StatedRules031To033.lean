module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.1 Algebraic function simplification: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.4.1 #87 -/
def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:87"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))))]
  independent := ["a", "r", "b", "s", "p"]
  conditions := [.int (.var "p")]
  priority := 203161
  description := "RUBI 1.4.1 #87"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:87" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#87"

/-- The heads `rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #88 -/
def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:88"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))))]
  independent := ["a", "r", "b", "s", "c", "t", "p"]
  conditions := [.int (.var "p")]
  priority := 203162
  description := "RUBI 1.4.1 #88"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:88" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#88"

/-- The heads `rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #89 -/
def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))))]
  independent := ["a", "r", "b", "s", "c", "t", "d", "q", "p"]
  conditions := [.int (.var "p")]
  priority := 203163
  description := "RUBI 1.4.1 #89"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:89" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#89"

/-- The heads `rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
