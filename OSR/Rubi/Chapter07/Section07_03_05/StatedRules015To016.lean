module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.5 u (a+b arctanh(c+d x))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.3.2 #15 -/
def rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated : CalculusRule where
  id := "integration.rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["c", "d", "e", "f", "n"]
  conditions := [.nrat (.var "n")]
  priority := 207533
  description := "RUBI 7.3.2 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:15" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#15"

/-- The heads `rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 7.3.2 #16 -/
def rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated : CalculusRule where
  id := "integration.rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["c", "d", "e", "f", "n"]
  conditions := [.nrat (.var "n")]
  priority := 207534
  description := "RUBI 7.3.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:16" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#16"

/-- The heads `rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
