module

public import OSR.Heads.OffCutComplex
public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 2.3 #84 -/
def rubi02_03Rule103FunctionTimesExpPowerRewriting : CalculusRule where
  id := "integration.rubi02_03Rule103FunctionTimesExpPowerRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:84"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")) (.pow (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))))]
  independent := ["u", "a", "F", "v0", "v1", "b", "w0", "w1", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1),
    .or (.ne (.app2 .add (.var "w1") (.app2 .mul (.int (-1)) (.var "v1"))) (.int 0)) (.offCutComplex (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "w0") (.app2 .mul (.int (-1)) (.var "v0")))))))]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))))]
  priority := 203410
  description := "RUBI 2.3 #84"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:84" "2 Exponentials/2.3 Miscellaneous exponentials.m#84"

noncomputable def rubi02_03Rule103FunctionTimesExpPowerRewriting.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

/-- RUBI 2.3 #85 -/
def rubi02_03Rule104FunctionTimesExpPowerRewriting : CalculusRule where
  id := "integration.rubi02_03Rule104FunctionTimesExpPowerRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:85"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "G") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "G") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")) (.pow (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))))]
  independent := ["u", "a", "F", "v0", "v1", "b", "G", "w0", "w1", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1),
    .ne (.var "G") (.int 1),
    .or (.ne (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.var "w1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.var "v1"))) (.int 0)) (.offCutComplex (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .mul (.pow (.var "G") (.var "w0")) (.pow (.pow (.var "F") (.var "v0")) (.int (-1)))))))]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))))]
  priority := 203411
  description := "RUBI 2.3 #85"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:85" "2 Exponentials/2.3 Miscellaneous exponentials.m#85"

noncomputable def rubi02_03Rule104FunctionTimesExpPowerRewriting.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

end

end OSR.Rubi
