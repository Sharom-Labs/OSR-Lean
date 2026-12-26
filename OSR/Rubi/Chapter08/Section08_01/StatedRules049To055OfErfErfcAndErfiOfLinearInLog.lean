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

end

end OSR.Rubi
