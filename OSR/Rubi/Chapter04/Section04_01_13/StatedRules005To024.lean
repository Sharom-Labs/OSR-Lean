module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.13 (d+e x)^m sin(a+b x+c x^2)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.13 #5 -/
def rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))]
  independent := ["a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 204657
  description := "RUBI 4.1.13 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:5" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#5"

/-- The heads `rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.13 #6 -/
def rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))]
  independent := ["a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 204658
  description := "RUBI 4.1.13 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:6" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#6"

/-- The heads `rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.13 #23 -/
def rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 204675
  description := "RUBI 4.1.13 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:23" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#23"

/-- The heads `rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.13 #24 -/
def rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 204676
  description := "RUBI 4.1.13 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:24" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#24"

/-- The heads `rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
