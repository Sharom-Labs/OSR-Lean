module

public import OSR.Heads.Erfc
public import OSR.Heads.Erfi
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.1 Error functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.1 #1 -/
def rubi08_01Rule001ErfClosedForm : CalculusRule where
  id := "integration.rubi08_01Rule001ErfClosedForm"; legacyId := some "rubi:8 Special functions/8.1 Error functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.const .pi) (.int 2))) (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207779
  description := "RUBI 8.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:1" "8 Special functions/8.1 Error functions.m#1"

/-- The heads `rubi08_01Rule001ErfClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule001ErfClosedForm.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #2 -/
def rubi08_01Rule002ErfcClosedForm : CalculusRule where
  id := "integration.rubi08_01Rule002ErfcClosedForm"; legacyId := some "rubi:8 Special functions/8.1 Error functions:2"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.const .pi) (.int 2))) (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207780
  description := "RUBI 8.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:2" "8 Special functions/8.1 Error functions.m#2"

/-- The heads `rubi08_01Rule002ErfcClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule002ErfcClosedForm.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #3 -/
def rubi08_01Rule003ErfiClosedForm : CalculusRule where
  id := "integration.rubi08_01Rule003ErfiClosedForm"; legacyId := some "rubi:8 Special functions/8.1 Error functions:3"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207781
  description := "RUBI 8.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:3" "8 Special functions/8.1 Error functions.m#3"

/-- The heads `rubi08_01Rule003ErfiClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule003ErfiClosedForm.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #4 -/
def rubi08_01Rule004ErfSquaredReduction : CalculusRule where
  id := "integration.rubi08_01Rule004ErfSquaredReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207782
  description := "RUBI 8.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:4" "8 Special functions/8.1 Error functions.m#4"

/-- The heads `rubi08_01Rule004ErfSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule004ErfSquaredReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #5 -/
def rubi08_01Rule005ErfcSquaredReduction : CalculusRule where
  id := "integration.rubi08_01Rule005ErfcSquaredReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207783
  description := "RUBI 8.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:5" "8 Special functions/8.1 Error functions.m#5"

/-- The heads `rubi08_01Rule005ErfcSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule005ErfcSquaredReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #6 -/
def rubi08_01Rule006ErfiSquaredReduction : CalculusRule where
  id := "integration.rubi08_01Rule006ErfiSquaredReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207784
  description := "RUBI 8.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:6" "8 Special functions/8.1 Error functions.m#6"

/-- The heads `rubi08_01Rule006ErfiSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule006ErfiSquaredReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #7 -/
def rubi08_01Rule007ErfPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule007ErfPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207785
  description := "RUBI 8.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:7" "8 Special functions/8.1 Error functions.m#7"

/-- The heads `rubi08_01Rule007ErfPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule007ErfPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #8 -/
def rubi08_01Rule008ErfcPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule008ErfcPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207786
  description := "RUBI 8.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:8" "8 Special functions/8.1 Error functions.m#8"

/-- The heads `rubi08_01Rule008ErfcPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule008ErfcPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #9 -/
def rubi08_01Rule009ErfiPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule009ErfiPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:9"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207787
  description := "RUBI 8.1 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:9" "8 Special functions/8.1 Error functions.m#9"

/-- The heads `rubi08_01Rule009ErfiPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule009ErfiPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #11 -/
def rubi08_01Rule011ErfcOverXReduction : CalculusRule where
  id := "integration.rubi08_01Rule011ErfcOverXReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app1 .ln (.var "x")) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutReal := [(.var "x")]
  offCutComplex := [(.var "x")]
  priority := 207789
  description := "RUBI 8.1 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:11" "8 Special functions/8.1 Error functions.m#11"

/-- The heads `rubi08_01Rule011ErfcOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule011ErfcOverXReduction.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfc]

/-- RUBI 8.1 #13 -/
def rubi08_01Rule013LinearPowerTimesErfReduction : CalculusRule where
  id := "integration.rubi08_01Rule013LinearPowerTimesErfReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207791
  description := "RUBI 8.1 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:13" "8 Special functions/8.1 Error functions.m#13"

/-- The heads `rubi08_01Rule013LinearPowerTimesErfReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule013LinearPowerTimesErfReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #14 -/
def rubi08_01Rule014LinearPowerTimesErfcReduction : CalculusRule where
  id := "integration.rubi08_01Rule014LinearPowerTimesErfcReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207792
  description := "RUBI 8.1 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:14" "8 Special functions/8.1 Error functions.m#14"

/-- The heads `rubi08_01Rule014LinearPowerTimesErfcReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule014LinearPowerTimesErfcReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #15 -/
def rubi08_01Rule015LinearPowerTimesErfiReduction : CalculusRule where
  id := "integration.rubi08_01Rule015LinearPowerTimesErfiReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207793
  description := "RUBI 8.1 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:15" "8 Special functions/8.1 Error functions.m#15"

/-- The heads `rubi08_01Rule015LinearPowerTimesErfiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule015LinearPowerTimesErfiReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #16 -/
def rubi08_01Rule016XPowerTimesErfSquaredReduction : CalculusRule where
  id := "integration.rubi08_01Rule016XPowerTimesErfSquaredReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.or (.int (.var "m")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207794
  description := "RUBI 8.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:16" "8 Special functions/8.1 Error functions.m#16"

/-- The heads `rubi08_01Rule016XPowerTimesErfSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule016XPowerTimesErfSquaredReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #17 -/
def rubi08_01Rule017XPowerTimesErfcSquaredReduction : CalculusRule where
  id := "integration.rubi08_01Rule017XPowerTimesErfcSquaredReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "b")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.or (.int (.var "m")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207795
  description := "RUBI 8.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:17" "8 Special functions/8.1 Error functions.m#17"

/-- The heads `rubi08_01Rule017XPowerTimesErfcSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #18 -/
def rubi08_01Rule018XPowerTimesErfiSquaredReduction : CalculusRule where
  id := "integration.rubi08_01Rule018XPowerTimesErfiSquaredReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.or (.int (.var "m")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207796
  description := "RUBI 8.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:18" "8 Special functions/8.1 Error functions.m#18"

/-- The heads `rubi08_01Rule018XPowerTimesErfiSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule018XPowerTimesErfiSquaredReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #19 -/
def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.var "x")])) (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207797
  description := "RUBI 8.1 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:19" "8 Special functions/8.1 Error functions.m#19"

/-- The heads `rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #20 -/
def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.var "x")])) (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207798
  description := "RUBI 8.1 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:20" "8 Special functions/8.1 Error functions.m#20"

/-- The heads `rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #21 -/
def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.var "x")])) (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207799
  description := "RUBI 8.1 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:21" "8 Special functions/8.1 Error functions.m#21"

/-- The heads `rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #22 -/
def rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207800
  description := "RUBI 8.1 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:22" "8 Special functions/8.1 Error functions.m#22"

/-- The heads `rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #23 -/
def rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207801
  description := "RUBI 8.1 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:23" "8 Special functions/8.1 Error functions.m#23"

/-- The heads `rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #24 -/
def rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207802
  description := "RUBI 8.1 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:24" "8 Special functions/8.1 Error functions.m#24"

/-- The heads `rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfi]

end

end OSR.Rubi
