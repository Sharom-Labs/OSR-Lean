module

public import OSR.Heads.Erfi
public import OSR.Heads.HypergeometricPFQ
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.1 Error functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.1 #10 -/
def rubi08_01Rule010ErfOverXClosedForm : CalculusRule where
  id := "integration.rubi08_01Rule010ErfOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.1 Error functions:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))])))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207788
  description := "RUBI 8.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:10" "8 Special functions/8.1 Error functions.m#10"

/-- The heads `rubi08_01Rule010ErfOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule010ErfOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.1 #12 -/
def rubi08_01Rule012ErfiOverXClosedForm : CalculusRule where
  id := "integration.rubi08_01Rule012ErfiOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.1 Error functions:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))])))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207790
  description := "RUBI 8.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:12" "8 Special functions/8.1 Error functions.m#12"

/-- The heads `rubi08_01Rule012ErfiOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule012ErfiOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.erfi, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.1 #28 -/
def rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm : CalculusRule where
  id := "integration.rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm"; legacyId := some "rubi:8 Special functions/8.1 Error functions:28"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .exp (.var "c"))) (.pow (.var "x") (.int 2))) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.int 1), (.int 1), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.int 2), (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))])))
  independent := ["c", "d", "b"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207806
  description := "RUBI 8.1 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:28" "8 Special functions/8.1 Error functions.m#28"

/-- The heads `rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.1 #30 -/
def rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm : CalculusRule where
  id := "integration.rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm"; legacyId := some "rubi:8 Special functions/8.1 Error functions:30"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .exp (.var "c"))) (.pow (.var "x") (.int 2))) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.int 1), (.int 1), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))])))
  independent := ["c", "d", "b"]
  conditions := [.eq (.var "d") (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207808
  description := "RUBI 8.1 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:30" "8 Special functions/8.1 Error functions.m#30"

/-- The heads `rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm.heads : List HeadSemantics := [OSR.Heads.erfi, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.1 #40 -/
def rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm : CalculusRule where
  id := "integration.rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.1 Error functions:40"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app1 .exp (.var "c"))) (.var "x")) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.int 1), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))])))
  independent := ["c", "d", "b"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207818
  description := "RUBI 8.1 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:40" "8 Special functions/8.1 Error functions.m#40"

/-- The heads `rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.1 #42 -/
def rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm : CalculusRule where
  id := "integration.rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.1 Error functions:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app1 .exp (.var "c"))) (.var "x")) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.int 1), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))])))
  independent := ["c", "d", "b"]
  conditions := [.eq (.var "d") (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207820
  description := "RUBI 8.1 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:42" "8 Special functions/8.1 Error functions.m#42"

/-- The heads `rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.erfi, OSR.Heads.hypergeometricPFQ]

end

end OSR.Rubi
