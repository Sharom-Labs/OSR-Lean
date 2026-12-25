module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.3 Miscellaneous integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.4 #8 -/
def rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:8"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.pow (.var "x") (.app2 .add (.var "m") (.int 1)))])) (.pow (.var "x") (.var "m")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))]
  independent := ["m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0)]
  priority := 208174
  description := "RUBI 9.4 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:8" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#8"

/-- The heads `rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 9.4 #13 -/
def rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting : CalculusRule where
  id := "integration.rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "v0", "v1", "vn", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208181
  description := "RUBI 9.4 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:13" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#13"

/-- The heads `rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 9.4 #14 -/
def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting : CalculusRule where
  id := "integration.rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "m", "v0", "v1", "vn", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208182
  description := "RUBI 9.4 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:14" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#14"

/-- The heads `rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
