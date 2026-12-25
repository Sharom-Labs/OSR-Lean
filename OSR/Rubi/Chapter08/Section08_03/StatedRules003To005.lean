module

public import OSR.Heads.EulerGamma
public import OSR.Heads.ExpIntegralE
public import OSR.Heads.Gamma
public import OSR.Heads.HypergeometricPFQ
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.3 Exponential integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.3 #3 -/
def rubi08_03Rule003ExpIntegralEOverXClosedForm : CalculusRule where
  id := "integration.rubi08_03Rule003ExpIntegralEOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.int 1), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "gamma"⟩ (.args []))) (.app1 .ln (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207905
  description := "RUBI 8.3 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:3" "8 Special functions/8.3 Exponential integral functions.m#3"

/-- The heads `rubi08_03Rule003ExpIntegralEOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule003ExpIntegralEOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.expIntegralE, OSR.Heads.hypergeometricPFQ, OSR.Heads.eulerGamma]

/-- RUBI 8.3 #3 with `b > 0`. -/
def rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.int 1), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "gamma"⟩ (.args []))) (.app1 .ln (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 207905
  description := "RUBI 8.3 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:3" "8 Special functions/8.3 Exponential integral functions.m#3"

/-- The heads `rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate.heads : List HeadSemantics := rubi08_03Rule003ExpIntegralEOverXClosedForm.heads

/-- RUBI 8.3 #5 -/
def rubi08_03Rule005XPowerTimesExpIntegralEClosedForm : CalculusRule where
  id := "integration.rubi08_03Rule005XPowerTimesExpIntegralEClosedForm"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1))]))) (.app1 .ln (.var "x"))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 2)), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207907
  description := "RUBI 8.3 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:5" "8 Special functions/8.3 Exponential integral functions.m#5"

/-- The heads `rubi08_03Rule005XPowerTimesExpIntegralEClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads : List HeadSemantics := [OSR.Heads.gamma, OSR.Heads.expIntegralE, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.3 #5 with `b > 0`. -/
def rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1))]))) (.app1 .ln (.var "x"))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 2)), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 207907
  description := "RUBI 8.3 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:5" "8 Special functions/8.3 Exponential integral functions.m#5"

/-- The heads `rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate.heads : List HeadSemantics := rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads

end

end OSR.Rubi
