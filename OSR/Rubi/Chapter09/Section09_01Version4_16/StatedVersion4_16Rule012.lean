module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.1 Integrand simplification rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.1 #12 -/
def rubi09_01Version4_16Rule012FunctionRewriting : CalculusRule where
  id := "integration.rubi09_01Version4_16Rule012FunctionRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "a") (.fn "u" (.args [(.var "x")])))
  result := (.app2 .mul (.var "a") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["a"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 208098
  description := "RUBI 9.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:12" "9 Miscellaneous/9.1 Integrand simplification rules.m#12"

/-- The heads `rubi09_01Version4_16Rule012FunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_01Version4_16Rule012FunctionRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
