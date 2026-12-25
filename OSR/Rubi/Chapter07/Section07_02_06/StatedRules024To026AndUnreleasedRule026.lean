module

public import OSR.Heads.Derivative
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.2.6 Miscellaneous inverse hyperbolic cosine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 7.2.6 #24 -/
def rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts : CalculusRule where
  id := "integration.rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m:24"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207261
  description := "Rubi 4.17.3.0 7.2.6 #24"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#24"

/-- The heads `rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 7.2.6 #24 -/
def rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting : CalculusRule where
  id := "integration.rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:24"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arccosh (.fn "u" (.args [(.var "x")])))))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int 2)))) (.var "n")))]
  independent := ["n"]
  conditions := [.int (.var "n"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "n") (.int 0)]
  priority := 207262
  description := "RUBI 7.2.6 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:24" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#24"

/-- The heads `rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 7.2.6 #25 -/
def rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting : CalculusRule where
  id := "integration.rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arccosh (.fn "u" (.args [(.var "x")]))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int 2)))) (.var "n"))))]
  independent := ["m", "n"]
  conditions := [.rat (.var "m"),
    .int (.var "n"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207263
  description := "RUBI 7.2.6 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:25" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#25"

/-- The heads `rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 7.2.6 #26 -/
def rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts : CalculusRule where
  id := "integration.rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:26"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207264
  description := "RUBI 7.2.6 #26"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:26" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#26"

/-- The heads `rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

end

end OSR.Rubi
