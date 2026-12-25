module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.1.1 (a+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.1 #12 -/
def rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 203848
  description := "RUBI 4.1.1.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:12" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#12"

/-- The heads `rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.1.1 #19 -/
def rubi04_01_01_01Rule022PowerOfLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_01_01Rule022PowerOfLinearInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .nint (.app2 .mul (.int 2) (.var "n")),
    .ge (.int 0) (.var "a"),
    .int (.fn "k" (.args [(.var "n")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203855
  description := "RUBI 4.1.1.1 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:19" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#19"

/-- The heads `rubi04_01_01_01Rule022PowerOfLinearInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule022PowerOfLinearInSinRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
