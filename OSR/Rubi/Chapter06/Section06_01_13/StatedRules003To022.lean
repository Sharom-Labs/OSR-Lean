module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.1.13 #3 -/
def rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))]
  independent := ["a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 206696
  description := "RUBI 6.1.13 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:3" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#3"

/-- The heads `rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.1.13 #4 -/
def rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))]
  independent := ["a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 206697
  description := "RUBI 6.1.13 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:4" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#4"

/-- The heads `rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.1.13 #21 -/
def rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 206714
  description := "RUBI 6.1.13 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:21" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#21"

/-- The heads `rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.1.13 #22 -/
def rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 206715
  description := "RUBI 6.1.13 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:22" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#22"

/-- The heads `rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
