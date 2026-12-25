module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.1 Algebraic function simplification: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.1 #13 -/
def rubi01_04_01Rule011XPowerTimesFunctionUnevaluated : CalculusRule where
  id := "integration.rubi01_04_01Rule011XPowerTimesFunctionUnevaluated"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "u" (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "u" (.args [(.var "x")]))))]
  independent := ["c", "m"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 203144
  description := "RUBI 9.1 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:13" "9 Miscellaneous/9.1 Integrand simplification rules.m#13"

/-- The heads `rubi01_04_01Rule011XPowerTimesFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule011XPowerTimesFunctionUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
