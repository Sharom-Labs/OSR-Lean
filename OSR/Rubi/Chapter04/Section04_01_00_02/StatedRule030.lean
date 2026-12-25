module

public import OSR.Heads.Hypergeometric2F1
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.0.2 (a trg)^m (b tan)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.2 #27 -/
def rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm : CalculusRule where
  id := "integration.rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:27"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.var "n") (.int 3)) (.pow (.int 2) (.int (-1)))), (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))])))
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.nint (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203821
  description := "RUBI 4.1.0.2 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:27" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#27"

/-- The heads `rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

end

end OSR.Rubi
