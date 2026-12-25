module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.5 #18 -/
def rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.defined (.app1 .ln (.var "c")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.int 2))))]
  priority := 17823
  description := "RUBI 1.1.3.5 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#18"

noncomputable def rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
