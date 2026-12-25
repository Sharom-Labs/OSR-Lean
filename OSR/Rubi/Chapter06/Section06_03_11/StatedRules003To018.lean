module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.3.11 (e x)^m (a+b tanh(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.3.11 #3 -/
def rubi06_03_11Rule003PowerOfLinearInTanhOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_03_11Rule003PowerOfLinearInTanhOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206722
  description := "RUBI 6.3.11 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:3" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#3"

/-- The heads `rubi06_03_11Rule003PowerOfLinearInTanhOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule003PowerOfLinearInTanhOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.3.11 #4 -/
def rubi06_03_11Rule004PowerOfLinearInCothOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_03_11Rule004PowerOfLinearInCothOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206723
  description := "RUBI 6.3.11 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:4" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#4"

/-- The heads `rubi06_03_11Rule004PowerOfLinearInCothOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule004PowerOfLinearInCothOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.3.11 #7 -/
def rubi06_03_11Rule007PowerOfLinearInTanhOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_03_11Rule007PowerOfLinearInTanhOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  independent := ["a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206726
  description := "RUBI 6.3.11 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:7" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#7"

/-- The heads `rubi06_03_11Rule007PowerOfLinearInTanhOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule007PowerOfLinearInTanhOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.3.11 #8 -/
def rubi06_03_11Rule008PowerOfLinearInCothOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_03_11Rule008PowerOfLinearInCothOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  independent := ["a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206727
  description := "RUBI 6.3.11 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:8" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#8"

/-- The heads `rubi06_03_11Rule008PowerOfLinearInCothOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule008PowerOfLinearInCothOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.3.11 #13 -/
def rubi06_03_11Rule013XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_03_11Rule013XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206732
  description := "RUBI 6.3.11 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:13" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#13"

/-- The heads `rubi06_03_11Rule013XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule013XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.3.11 #14 -/
def rubi06_03_11Rule014XPowerTimesPowerOfLinearInCothOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_03_11Rule014XPowerTimesPowerOfLinearInCothOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206733
  description := "RUBI 6.3.11 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:14" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#14"

/-- The heads `rubi06_03_11Rule014XPowerTimesPowerOfLinearInCothOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule014XPowerTimesPowerOfLinearInCothOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.3.11 #17 -/
def rubi06_03_11Rule017XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_03_11Rule017XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206736
  description := "RUBI 6.3.11 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:17" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#17"

/-- The heads `rubi06_03_11Rule017XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule017XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.3.11 #18 -/
def rubi06_03_11Rule018XPowerTimesPowerOfLinearInCothOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_03_11Rule018XPowerTimesPowerOfLinearInCothOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206737
  description := "RUBI 6.3.11 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:18" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#18"

/-- The heads `rubi06_03_11Rule018XPowerTimesPowerOfLinearInCothOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule018XPowerTimesPowerOfLinearInCothOfBinomialUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
