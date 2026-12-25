module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: statements with a factor taken out of a power (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.1.4 #6 -/
def rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting : CalculusRule where
  id := "integration.rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "r", "q", "a", "b", "c", "n", "p"]
  conditions := [.or (.int (.var "m")) (.defined (.app1 .ln (.var "f"))),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 203479
  description := "RUBI 3.1.4 #6"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:6" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#6"

/-- The heads `rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 3.1.4 #15 -/
def rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting : CalculusRule where
  id := "integration.rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "q"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e1") (.var "e2")) (.pow (.app2 .mul (.var "d1") (.var "d2")) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "q")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e1") (.var "e2")) (.pow (.app2 .mul (.var "d1") (.var "d2")) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["m", "d1", "e1", "q", "d2", "e2", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0),
    .ne (.var "d1") (.int 0),
    .ne (.var "d2") (.int 0),
    .ne (.var "e1") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e1") (.var "e2")) (.pow (.app2 .mul (.var "d1") (.var "d2")) (.int (-1)))) (.pow (.var "x") (.int 2))))]
  priority := 203489
  description := "RUBI 3.1.4 #15"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:15" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#15"

/-- The heads `rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
