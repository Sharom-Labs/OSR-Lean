module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.1.1 (a+b x)^m: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.1 #10 -/
def rubi01_01_01_01Rule031FunctionRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule031FunctionRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  priority := 200024
  description := "RUBI 9.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:10" "9 Miscellaneous/9.1 Integrand simplification rules.m#10"

/-- The heads `rubi01_01_01_01Rule031FunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_01Rule031FunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 9.1 #11 -/
def rubi01_01_01_01Rule032FunctionRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule032FunctionRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.int 0) (.app2 .mul (.var "a") (.head ⟨"nums1", "i"⟩ (.args [])))) (.fn "u" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .add (.int 0) (.app2 .mul (.var "a") (.head ⟨"nums1", "i"⟩ (.args [])))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["a"]
  conditions := [.eq (.pow (.var "a") (.int 2)) (.int 1)]
  priority := 200025
  description := "RUBI 9.1 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:11" "9 Miscellaneous/9.1 Integrand simplification rules.m#11"

/-- The heads `rubi01_01_01_01Rule032FunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_01Rule032FunctionRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

end

end OSR.Rubi
