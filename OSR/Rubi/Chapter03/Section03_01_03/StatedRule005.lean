module

public import OSR.Heads.PolyLog
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.1.3 (d+e x^r)^q (a+b log(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.1.3 #2 -/
def rubi03_01_03Rule005LogOverLinearClosedForm : CalculusRule where
  id := "integration.rubi03_01_03Rule005LogOverLinearClosedForm"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.var "x"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")))])))
  independent := ["c", "d", "e"]
  conditions := [.eq (.app2 .add (.var "e") (.app2 .mul (.var "c") (.var "d"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.var "x"))]
  priority := 203452
  description := "RUBI 3.1.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:2" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#2"

/-- The heads `rubi03_01_03Rule005LogOverLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_03Rule005LogOverLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog]

end

end OSR.Rubi
