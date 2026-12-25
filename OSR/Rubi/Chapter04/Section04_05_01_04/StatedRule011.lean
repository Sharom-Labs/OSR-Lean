module

public import OSR.Heads.AppellF1
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.5.1.4 (d tan)^n (a+b sec)^m: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.4 #11 -/
def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm : CalculusRule where
  id := "integration.rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))), (.app2 .add (.var "m") (.var "n")), (.int 1), (.app2 .mul (.app2 .add (.var "m") (.int 3)) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))), (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))])))
  independent := ["e", "c", "d", "m", "a", "b", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .nint (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205111
  description := "RUBI 4.5.1.4 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:11" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#11"

/-- The heads `rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- RUBI 4.5.1.4 #11 for `a > 0`, off the poles. -/
def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))), (.app2 .add (.var "m") (.var "n")), (.int 1), (.app2 .mul (.app2 .add (.var "m") (.int 3)) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))), (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))])))
  independent := ["e", "c", "d", "m", "a", "b", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .nint (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.var "a") (.int 0),
    .or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))]
  priority := 205111
  description := "RUBI 4.5.1.4 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:11" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#11"

/-- The heads `rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate.heads : List HeadSemantics := rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm.heads

end

end OSR.Rubi
