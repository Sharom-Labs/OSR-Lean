module

public import OSR.Heads.Erfc
public import OSR.Heads.Erfi
public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.RubiProvenance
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

/-- RUBI 8.1 #25 -/
def rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.var "c")) (.app2 .root (.const .pi) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["c", "d", "b", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207803
  description := "RUBI 8.1 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:25" "8 Special functions/8.1 Error functions.m#25"

/-- The heads `rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #26 -/
def rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.var "c"))) (.app2 .root (.const .pi) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["c", "d", "b", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207804
  description := "RUBI 8.1 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:26" "8 Special functions/8.1 Error functions.m#26"

/-- The heads `rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #27 -/
def rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.var "c")) (.app2 .root (.const .pi) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["c", "d", "b", "n"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207805
  description := "RUBI 8.1 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:27" "8 Special functions/8.1 Error functions.m#27"

/-- The heads `rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #29 -/
def rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion : CalculusRule where
  id := "integration.rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.var "I1") (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207807
  description := "RUBI 8.1 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:29" "8 Special functions/8.1 Error functions.m#29"

/-- The heads `rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfc]

/-- RUBI 8.1 #31 -/
def rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207809
  description := "RUBI 8.1 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:31" "8 Special functions/8.1 Error functions.m#31"

/-- The heads `rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #32 -/
def rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207810
  description := "RUBI 8.1 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:32" "8 Special functions/8.1 Error functions.m#32"

/-- The heads `rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #33 -/
def rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207811
  description := "RUBI 8.1 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:33" "8 Special functions/8.1 Error functions.m#33"

/-- The heads `rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #34 -/
def rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction : CalculusRule where
  id := "integration.rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207812
  description := "RUBI 8.1 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:34" "8 Special functions/8.1 Error functions.m#34"

/-- The heads `rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #35 -/
def rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction : CalculusRule where
  id := "integration.rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207813
  description := "RUBI 8.1 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:35" "8 Special functions/8.1 Error functions.m#35"

/-- The heads `rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #36 -/
def rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction : CalculusRule where
  id := "integration.rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207814
  description := "RUBI 8.1 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:36" "8 Special functions/8.1 Error functions.m#36"

/-- The heads `rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #37 -/
def rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction : CalculusRule where
  id := "integration.rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207815
  description := "RUBI 8.1 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:37" "8 Special functions/8.1 Error functions.m#37"

/-- The heads `rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #38 -/
def rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction : CalculusRule where
  id := "integration.rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207816
  description := "RUBI 8.1 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:38" "8 Special functions/8.1 Error functions.m#38"

/-- The heads `rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #39 -/
def rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction : CalculusRule where
  id := "integration.rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207817
  description := "RUBI 8.1 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:39" "8 Special functions/8.1 Error functions.m#39"

/-- The heads `rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #41 -/
def rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion : CalculusRule where
  id := "integration.rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207819
  description := "RUBI 8.1 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:41" "8 Special functions/8.1 Error functions.m#41"

/-- The heads `rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfc]

/-- RUBI 8.1 #43 -/
def rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction : CalculusRule where
  id := "integration.rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207821
  description := "RUBI 8.1 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:43" "8 Special functions/8.1 Error functions.m#43"

/-- The heads `rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #44 -/
def rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction : CalculusRule where
  id := "integration.rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207822
  description := "RUBI 8.1 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:44" "8 Special functions/8.1 Error functions.m#44"

/-- The heads `rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #45 -/
def rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction : CalculusRule where
  id := "integration.rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207823
  description := "RUBI 8.1 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:45" "8 Special functions/8.1 Error functions.m#45"

/-- The heads `rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #46 -/
def rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207824
  description := "RUBI 8.1 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:46" "8 Special functions/8.1 Error functions.m#46"

/-- The heads `rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #47 -/
def rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207825
  description := "RUBI 8.1 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:47" "8 Special functions/8.1 Error functions.m#47"

/-- The heads `rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #48 -/
def rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207826
  description := "RUBI 8.1 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:48" "8 Special functions/8.1 Error functions.m#48"

/-- The heads `rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #49 -/
def rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:49"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207827
  description := "RUBI 8.1 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:49" "8 Special functions/8.1 Error functions.m#49"

/-- The heads `rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #50 -/
def rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:50"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207828
  description := "RUBI 8.1 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:50" "8 Special functions/8.1 Error functions.m#50"

/-- The heads `rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #51 -/
def rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:51"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207829
  description := "RUBI 8.1 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:51" "8 Special functions/8.1 Error functions.m#51"

/-- The heads `rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #53 -/
def rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207831
  description := "RUBI 8.1 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:53" "8 Special functions/8.1 Error functions.m#53"

/-- The heads `rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #54 -/
def rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207832
  description := "RUBI 8.1 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:54" "8 Special functions/8.1 Error functions.m#54"

/-- The heads `rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #55 -/
def rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207833
  description := "RUBI 8.1 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:55" "8 Special functions/8.1 Error functions.m#55"

/-- The heads `rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #56 -/
def rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion : CalculusRule where
  id := "integration.rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207834
  description := "RUBI 8.1 #56"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:56" "8 Special functions/8.1 Error functions.m#56"

/-- The heads `rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erf]

/-- RUBI 8.1 #57 -/
def rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion : CalculusRule where
  id := "integration.rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207835
  description := "RUBI 8.1 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:57" "8 Special functions/8.1 Error functions.m#57"

/-- The heads `rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erfc]

/-- RUBI 8.1 #58 -/
def rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion : CalculusRule where
  id := "integration.rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207836
  description := "RUBI 8.1 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:58" "8 Special functions/8.1 Error functions.m#58"

/-- The heads `rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erfi]

/-- RUBI 8.1 #59 -/
def rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion : CalculusRule where
  id := "integration.rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207837
  description := "RUBI 8.1 #59"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:59" "8 Special functions/8.1 Error functions.m#59"

/-- The heads `rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erf]

/-- RUBI 8.1 #60 -/
def rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion : CalculusRule where
  id := "integration.rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207838
  description := "RUBI 8.1 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:60" "8 Special functions/8.1 Error functions.m#60"

/-- The heads `rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erfc]

/-- RUBI 8.1 #61 -/
def rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion : CalculusRule where
  id := "integration.rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207839
  description := "RUBI 8.1 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:61" "8 Special functions/8.1 Error functions.m#61"

/-- The heads `rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erfi]

/-- RUBI 8.1 #62 -/
def rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion : CalculusRule where
  id := "integration.rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207840
  description := "RUBI 8.1 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:62" "8 Special functions/8.1 Error functions.m#62"

/-- The heads `rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #63 -/
def rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion : CalculusRule where
  id := "integration.rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207841
  description := "RUBI 8.1 #63"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:63" "8 Special functions/8.1 Error functions.m#63"

/-- The heads `rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #64 -/
def rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion : CalculusRule where
  id := "integration.rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207842
  description := "RUBI 8.1 #64"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:64" "8 Special functions/8.1 Error functions.m#64"

/-- The heads `rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #65 -/
def rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion : CalculusRule where
  id := "integration.rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207843
  description := "RUBI 8.1 #65"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:65" "8 Special functions/8.1 Error functions.m#65"

/-- The heads `rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #66 -/
def rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion : CalculusRule where
  id := "integration.rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207844
  description := "RUBI 8.1 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:66" "8 Special functions/8.1 Error functions.m#66"

/-- The heads `rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #67 -/
def rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion : CalculusRule where
  id := "integration.rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207845
  description := "RUBI 8.1 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:67" "8 Special functions/8.1 Error functions.m#67"

/-- The heads `rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads : List HeadSemantics := [OSR.Heads.erfi]

end

end OSR.Rubi
