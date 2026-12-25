module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.3 #16 -/
def rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "f") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "f") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n"]
  conditions := [.defined (.app1 .ln (.var "f")),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "f") (.int (-1)))) (.pow (.var "x") (.int 2))))]
  priority := 17821
  description := "RUBI 3.3 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:16" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#16"

noncomputable def rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
