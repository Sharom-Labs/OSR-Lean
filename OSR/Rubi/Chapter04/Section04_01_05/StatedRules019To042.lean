module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.5 trig^m (a cos+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.5 #19 -/
def rubi04_01_05Rule019SinPowerTimesPowerOfLinearInCosAndSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_05Rule019SinPowerTimesPowerOfLinearInCosAndSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 204292
  description := "RUBI 4.1.5 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:19" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#19"

/-- The heads `rubi04_01_05Rule019SinPowerTimesPowerOfLinearInCosAndSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_05Rule019SinPowerTimesPowerOfLinearInCosAndSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.5 #20 -/
def rubi04_01_05Rule020CosPowerTimesPowerOfLinearInCosAndSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_05Rule020CosPowerTimesPowerOfLinearInCosAndSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 204293
  description := "RUBI 4.1.5 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:20" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#20"

/-- The heads `rubi04_01_05Rule020CosPowerTimesPowerOfLinearInCosAndSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_05Rule020CosPowerTimesPowerOfLinearInCosAndSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.5 #39 -/
def rubi04_01_05Rule039CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_05Rule039CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  independent := ["c", "d", "m", "n", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 204312
  description := "RUBI 4.1.5 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:39" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#39"

/-- The heads `rubi04_01_05Rule039CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_05Rule039CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.5 #42 -/
def rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n")]
  priority := 204315
  description := "RUBI 4.1.5 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:42" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#42"

/-- The heads `rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
