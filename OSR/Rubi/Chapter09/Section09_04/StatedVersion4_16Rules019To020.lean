module

public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Sum
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.4 Miscellaneous integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.4 #19 -/
def rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting : CalculusRule where
  id := "integration.rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .mul (.app2 .mul (.int 4) (.var "k")) (.pow (.var "n") (.int (-1)))))) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.int (-1))))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1))))]
  priority := 208206
  description := "RUBI 9.4 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:19" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#19"

/-- The heads `rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.finiteSum]

/-- RUBI 9.4 #20 -/
def rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting : CalculusRule where
  id := "integration.rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.pow (.var "n") (.int (-1)))))) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.int (-1))))) (.int (-1))))]) (.args [(.int 1), (.var "n")])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1))))]
  priority := 208207
  description := "RUBI 9.4 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:20" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#20"

/-- The heads `rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.finiteSum]

end

end OSR.Rubi
