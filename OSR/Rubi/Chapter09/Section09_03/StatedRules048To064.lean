module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.3 Miscellaneous integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.4 #15 -/
def rubi09_03Rule048FunctionTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi09_03Rule048FunctionTimesTrinomialPowerRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208185
  description := "RUBI 9.4 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:15" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#15"

/-- The heads `rubi09_03Rule048FunctionTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule048FunctionTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 9.3 #59 -/
def rubi09_03Rule064FunctionUnevaluated : CalculusRule where
  id := "integration.rubi09_03Rule064FunctionUnevaluated"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:59"
  shape := .antiderivRec; x := "x"
  body := (.fn "u" (.args [(.var "x")]))
  result := (.var "I1")
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  priority := 208201
  description := "RUBI 9.3 #59"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:59" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#59"

/-- The heads `rubi09_03Rule064FunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule064FunctionUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
