module

public import OSR.Core.Calculus
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 6.5.10: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 6.5.10 #1 -/
def rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluated : CalculusRule where
  id := "integration.rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.10 (c+d x)^m (a+b sech)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "n"))))]
  independent := ["u0", "u1", "m", "v0", "v1", "n"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 206746
  description := "RUBI 6.5.10 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.10 (c+d x)^m (a+b sech)^n:1" "6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.10 (c+d x)^m (a+b sech)^n.m#1"

/-- RUBI 6.5.10 #2 -/
def rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluated : CalculusRule where
  id := "integration.rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.10 (c+d x)^m (a+b sech)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "n"))))]
  independent := ["u0", "u1", "m", "v0", "v1", "n"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 206747
  description := "RUBI 6.5.10 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.10 (c+d x)^m (a+b sech)^n:2" "6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.10 (c+d x)^m (a+b sech)^n.m#2"

end

end OSR.Rubi
