module

public import OSR.Heads.Hypergeometric2F1
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.1.1 (a+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.1 #10 -/
def rubi04_01_01_01Rule012SinPowerClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule012SinPowerClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:10"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.var "n") (.int 3)) (.pow (.int 2) (.int (-1)))), (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))])))
  independent := ["b", "c", "d", "n"]
  conditions := [.nint (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  priority := 203846
  description := "RUBI 4.1.1.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:10" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#10"

/-- The heads `rubi04_01_01_01Rule012SinPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule012SinPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- RUBI 4.1.1.1 #18 -/
def rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:18"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.var "a") (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "n"))), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "a") (.int (-1))))))])))
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .nint (.app2 .mul (.int 2) (.var "n")),
    .gt (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203854
  description := "RUBI 4.1.1.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:18" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#18"

/-- The heads `rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

end

end OSR.Rubi
