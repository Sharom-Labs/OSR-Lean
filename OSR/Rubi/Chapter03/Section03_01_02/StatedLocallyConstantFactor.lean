module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.1.2 #12 -/
def rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewriting : CalculusRule where
  id := "integration.rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewriting"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d1") (.pow (.var "x") (.var "q1"))) (.var "m1")) (.pow (.app2 .mul (.var "d2") (.pow (.var "x") (.var "q2"))) (.var "m2"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d1") (.pow (.var "x") (.var "q1"))) (.var "m1")) (.pow (.app2 .mul (.var "d2") (.pow (.var "x") (.var "q2"))) (.var "m2"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.var "m1") (.var "q1")) (.app2 .mul (.var "m2") (.var "q2")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.var "m1") (.var "q1")) (.app2 .mul (.var "m2") (.var "q2")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d1", "d2", "m1", "m2", "n", "p", "q1", "q2"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 11906
  description := "RUBI 3.1.2 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:12" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#12"

noncomputable def rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
