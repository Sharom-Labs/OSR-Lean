module

public import OSR.Heads.EulerGamma
public import OSR.Heads.Gamma
public import OSR.Heads.HypergeometricPFQ
public import OSR.Heads.IncompleteGamma
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.6 Gamma functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.6 #2 -/
def rubi08_06Rule002IncompleteGammaOverXClosedForm : CalculusRule where
  id := "integration.rubi08_06Rule002IncompleteGammaOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.int 0), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "gamma"⟩ (.args []))) (.app1 .ln (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207988
  description := "RUBI 8.6 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:2" "8 Special functions/8.6 Gamma functions.m#2"

/-- The heads `rubi08_06Rule002IncompleteGammaOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule002IncompleteGammaOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.incompleteGamma, OSR.Heads.hypergeometricPFQ, OSR.Heads.eulerGamma]

/-- RUBI 8.6 #2 with `b > 0`. -/
def rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.int 0), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "gamma"⟩ (.args []))) (.app1 .ln (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 207988
  description := "RUBI 8.6 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:2" "8 Special functions/8.6 Gamma functions.m#2"

/-- The heads `rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate.heads : List HeadSemantics := rubi08_06Rule002IncompleteGammaOverXClosedForm.heads

/-- RUBI 8.6 #5 -/
def rubi08_06Rule006IncompleteGammaOverXClosedForm : CalculusRule where
  id := "integration.rubi08_06Rule006IncompleteGammaOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.var "n")])) (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "n"))) (.pow (.pow (.var "n") (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.var "n"), (.var "n"), (.app2 .add (.int 1) (.var "n")), (.app2 .add (.int 1) (.var "n")), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))))
  independent := ["n", "b"]
  conditions := [.nint (.var "n"),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207991
  description := "RUBI 8.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:5" "8 Special functions/8.6 Gamma functions.m#5"

/-- The heads `rubi08_06Rule006IncompleteGammaOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule006IncompleteGammaOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.gamma, OSR.Heads.incompleteGamma, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.6 #6 with `b > 0`. -/
def rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.var "n")])) (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "n"))) (.pow (.pow (.var "n") (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.var "n"), (.var "n"), (.app2 .add (.int 1) (.var "n")), (.app2 .add (.int 1) (.var "n")), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))))
  independent := ["n", "b"]
  conditions := [.nint (.var "n"),
    .ne (.var "b") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 207991
  description := "RUBI 8.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:5" "8 Special functions/8.6 Gamma functions.m#5"

/-- The heads `rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate.heads : List HeadSemantics := rubi08_06Rule006IncompleteGammaOverXClosedForm.heads

end

end OSR.Rubi
