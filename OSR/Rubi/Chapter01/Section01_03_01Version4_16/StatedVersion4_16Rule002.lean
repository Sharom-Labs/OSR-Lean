module

public import OSR.Heads.Polynomial
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.1 P(x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.1 #2 -/
def rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.fn "P" (.args [(.var "x")])) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.fn "P" (.args [(.var "x")])) (.var "p")))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 203055
  description := "RUBI 1.3.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:2" "1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p.m#2"

/-- The heads `rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
