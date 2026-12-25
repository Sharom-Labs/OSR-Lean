module

public import OSR.Core.Calculus
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.2: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #37 -/
def rubi01_04_02Rule013QuadraticPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule013QuadraticPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:37"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p")))]
  independent := ["u0", "u1", "u2", "p"]
  conditions := [.ne (.var "u2") (.int 0),
    .or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 0))]
  priority := 203214
  description := "RUBI 1.3.4 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:37" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#37"

/-- RUBI 1.3.4 #38 -/
def rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["u0", "u1", "m", "v0", "v1", "v2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  priority := 203215
  description := "RUBI 1.3.4 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:38" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#38"

/-- RUBI 1.3.4 #39 -/
def rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.var "w2") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.var "w2") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["u0", "u1", "m", "v0", "v1", "n", "w0", "w1", "w2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "w2") (.int 0),
    .or (.ne (.var "w0") (.int 0)) (.ne (.var "w1") (.int 0))]
  priority := 203216
  description := "RUBI 1.3.4 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:39" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#39"

/-- RUBI 1.3.4 #40 -/
def rubi01_04_02Rule016TwoQuadraticPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule016TwoQuadraticPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["u0", "u1", "u2", "p", "v0", "v1", "v2", "q"]
  conditions := [.ne (.var "u2") (.int 0),
    .or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 0)),
    .ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  priority := 203217
  description := "RUBI 1.3.4 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:40" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#40"

end

end OSR.Rubi
