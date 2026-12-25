module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.1 u (a+b arctanh(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.3.1 #178 -/
def rubi07_03_01Version4_16Rule178FunctionTimesPowerOfLinearInArctanhOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi07_03_01Version4_16Rule178FunctionTimesPowerOfLinearInArctanhOfXPowerUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:178"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 207287
  description := "RUBI 7.3.1 #178"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:178" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#178"

/-- The heads `rubi07_03_01Version4_16Rule178FunctionTimesPowerOfLinearInArctanhOfXPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi07_03_01Version4_16Rule178FunctionTimesPowerOfLinearInArctanhOfXPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 7.3.1 #179 -/
def rubi07_03_01Version4_16Rule179FunctionTimesPowerOfLinearInArccothOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi07_03_01Version4_16Rule179FunctionTimesPowerOfLinearInArccothOfXPowerUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:179"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 207288
  description := "RUBI 7.3.1 #179"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:179" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#179"

/-- The heads `rubi07_03_01Version4_16Rule179FunctionTimesPowerOfLinearInArccothOfXPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi07_03_01Version4_16Rule179FunctionTimesPowerOfLinearInArccothOfXPowerUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
