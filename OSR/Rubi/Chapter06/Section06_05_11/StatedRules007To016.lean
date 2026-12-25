module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.5.11 (e x)^m (a+b sech(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.5.11 #7 -/
def rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  independent := ["a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206754
  description := "RUBI 6.5.11 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:7" "6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p.m#7"

/-- The heads `rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.5.11 #8 -/
def rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  independent := ["a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206755
  description := "RUBI 6.5.11 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:8" "6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p.m#8"

/-- The heads `rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.5.11 #15 -/
def rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206762
  description := "RUBI 6.5.11 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:15" "6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p.m#15"

/-- The heads `rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.5.11 #16 -/
def rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206763
  description := "RUBI 6.5.11 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:16" "6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p.m#16"

/-- The heads `rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
