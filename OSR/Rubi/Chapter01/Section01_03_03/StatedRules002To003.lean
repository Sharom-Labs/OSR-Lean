module

public import OSR.Heads.Polynomial
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.3 P(x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #42 -/
def rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["u0", "u1", "u2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u2") (.int 0),
    .or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 0))]
  priority := 203098
  description := "RUBI 1.3.4 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:42" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#42"

/-- The heads `rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.3.4 #43 -/
def rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["u0", "u1", "m", "v0", "v1", "v2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u1") (.int 0),
    .ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  priority := 203099
  description := "RUBI 1.3.4 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:43" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#43"

/-- The heads `rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
