module

public import OSR.Heads.CoshIntegral
public import OSR.Heads.EulerGamma
public import OSR.Heads.HypergeometricPFQ
public import OSR.Heads.SinhIntegral
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.5 Hyperbolic integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.5 #3 -/
def rubi08_05Rule003SinhIntegralOverXClosedForm : CalculusRule where
  id := "integration.rubi08_05Rule003SinhIntegralOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.var "b") (.var "x"))]))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207960
  description := "RUBI 8.5 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:3" "8 Special functions/8.5 Hyperbolic integral functions.m#3"

/-- The heads `rubi08_05Rule003SinhIntegralOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule003SinhIntegralOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.sinhIntegral, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.5 #4 -/
def rubi08_05Rule004CoshIntegralOverXClosedForm : CalculusRule where
  id := "integration.rubi08_05Rule004CoshIntegralOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.var "b") (.var "x"))])))) (.app2 .mul (.head ⟨"nums1", "gamma"⟩ (.args [])) (.app1 .ln (.var "x")))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207961
  description := "RUBI 8.5 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:4" "8 Special functions/8.5 Hyperbolic integral functions.m#4"

/-- The heads `rubi08_05Rule004CoshIntegralOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule004CoshIntegralOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.coshIntegral, OSR.Heads.hypergeometricPFQ, OSR.Heads.eulerGamma]

/-- RUBI 8.5 #4 with `b > 0`. -/
def rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.var "b") (.var "x"))])))) (.app2 .mul (.head ⟨"nums1", "gamma"⟩ (.args [])) (.app1 .ln (.var "x")))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 207961
  description := "RUBI 8.5 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:4" "8 Special functions/8.5 Hyperbolic integral functions.m#4"

/-- The heads `rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate.heads : List HeadSemantics := rubi08_05Rule004CoshIntegralOverXClosedForm.heads

end

end OSR.Rubi
