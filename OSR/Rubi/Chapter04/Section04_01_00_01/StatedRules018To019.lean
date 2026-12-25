module

public import OSR.Heads.Hypergeometric2F1
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.0.1 (a sin)^m (b trg)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.1 #12 -/
def rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm : CalculusRule where
  id := "integration.rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 3) (.var "m")) (.pow (.int 2) (.int (-1)))), (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))])))
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))]
  priority := 203780
  description := "RUBI 4.1.0.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:12" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#12"

/-- The heads `rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- RUBI 4.1.0.1 #12 for `m` that is not `-1, -3, …`. -/
def rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 3) (.var "m")) (.pow (.int 2) (.int (-1)))), (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))])))
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])),
    .or (.nint (.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1))))) (.gt (.var "m") (.int (-1)))]
  priority := 203780
  description := "RUBI 4.1.0.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:12" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#12"

/-- The heads `rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.heads : List HeadSemantics := rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm.heads

/-- RUBI 4.1.0.1 #13 -/
def rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm : CalculusRule where
  id := "integration.rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1))) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 3) (.var "m")) (.pow (.int 2) (.int (-1)))), (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))])))
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))]
  priority := 203781
  description := "RUBI 4.1.0.1 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:13" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#13"

/-- The heads `rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- RUBI 4.1.0.1 #13 for `m` that is not `-1, -3, …`. -/
def rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1))) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 3) (.var "m")) (.pow (.int 2) (.int (-1)))), (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))])))
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])),
    .or (.nint (.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1))))) (.gt (.var "m") (.int (-1)))]
  priority := 203781
  description := "RUBI 4.1.0.1 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:13" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#13"

/-- The heads `rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.heads : List HeadSemantics := rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm.heads

end

end OSR.Rubi
