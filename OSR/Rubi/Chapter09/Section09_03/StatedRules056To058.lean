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

/-- RUBI 9.3 #52 -/
def rubi09_03Rule056FunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule056FunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:52"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.var "x"), (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))]))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "f" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "a") (.int 2))) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))), (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.app2 .root (.var "a") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1))))])) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.app2 .root (.var "a") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.var "a") (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0),
    .defined (.app2 .root (.var "a") (.int 2))]
  excluded := [(.var "x")]
  priority := 208193
  description := "RUBI 9.3 #52"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:52" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#52"

/-- The heads `rubi09_03Rule056FunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule056FunctionSubstitution.heads : List HeadSemantics := []

/-- RUBI 9.3 #53 -/
def rubi09_03Rule057FunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule057FunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:53"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.var "x"), (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))]))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "f" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "c") (.int 2))) (.var "x"))) (.int (-1)))), (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .root (.var "c") (.int 2))) (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "c") (.int 2))) (.var "x"))) (.int (-1))))])) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .root (.var "c") (.int 2))) (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "c") (.int 2))) (.var "x"))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.var "x")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0),
    .defined (.app2 .root (.var "c") (.int 2))]
  priority := 208194
  description := "RUBI 9.3 #53"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:53" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#53"

/-- The heads `rubi09_03Rule057FunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule057FunctionSubstitution.heads : List HeadSemantics := []

/-- RUBI 9.3 #54 -/
def rubi09_03Rule058FunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule058FunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:54"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.var "x"), (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))]))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))) (.var "x")) (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1))))])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))) (.var "x")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2)) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 208195
  description := "RUBI 9.3 #54"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:54" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#54"

/-- The heads `rubi09_03Rule058FunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule058FunctionSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
