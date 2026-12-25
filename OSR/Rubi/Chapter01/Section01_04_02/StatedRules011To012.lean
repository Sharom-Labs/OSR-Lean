module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.2 Algebraic function normalization: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #35 -/
def rubi01_04_02Rule011FunctionPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule011FunctionPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:35"
  shape := .antiderivRec; x := "x"
  body := (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.fn "u" (.args [(.var "x")])) (.var "p")))]
  independent := ["p"]
  conditions := [.ne (.var "p") (.int 0)]
  priority := 203212
  description := "RUBI 1.3.4 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:35" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#35"

/-- The heads `rubi01_04_02Rule011FunctionPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule011FunctionPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #36 -/
def rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))))]
  independent := ["c", "m", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203213
  description := "RUBI 1.3.4 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:36" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#36"

/-- The heads `rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
