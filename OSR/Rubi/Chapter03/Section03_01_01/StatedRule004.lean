module

public import OSR.Heads.LogIntegral
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.1.1 (a+b log(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.1.1 #4 -/
def rubi03_01_01Rule004OneOverLogClosedForm : CalculusRule where
  id := "integration.rubi03_01_01Rule004OneOverLogClosedForm"; legacyId := some "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app1 .ln (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .mul (.var "c") (.var "x"))])) (.pow (.var "c") (.int (-1))))
  independent := ["c"]
  conditions := [.ne (.var "c") (.int 0)]
  offCutComplex := [(.app1 .ln (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.var "c") (.var "x"))]
  priority := 203435
  description := "RUBI 3.1.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:4" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#4"

/-- The heads `rubi03_01_01Rule004OneOverLogClosedForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_01Rule004OneOverLogClosedForm.heads : List HeadSemantics := [OSR.Heads.logIntegral]

end

end OSR.Rubi
