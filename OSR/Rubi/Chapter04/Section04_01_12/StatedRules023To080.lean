module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.12 (e x)^m (a+b sin(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #21 -/
def rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  independent := ["a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204581
  description := "RUBI 4.1.12 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:21" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#21"

/-- The heads `rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #22 -/
def rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  independent := ["a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204582
  description := "RUBI 4.1.12 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:22" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#22"

/-- The heads `rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #71 -/
def rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204637
  description := "RUBI 4.1.12 #71"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:71" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#71"

/-- The heads `rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #72 -/
def rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:72"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204638
  description := "RUBI 4.1.12 #72"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:72" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#72"

/-- The heads `rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
