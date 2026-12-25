module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: statements with a factor taken out of a power (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.1.5 #14 -/
def rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting : CalculusRule where
  id := "integration.rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["f", "g", "m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "d"))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))]
  priority := 207067
  description := "RUBI 7.1.5 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:14" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#14"

/-- The heads `rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.1.5 #16 -/
def rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting : CalculusRule where
  id := "integration.rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["h", "f", "g", "m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "d"))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))]
  priority := 207069
  description := "RUBI 7.1.5 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:16" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#16"

/-- The heads `rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
