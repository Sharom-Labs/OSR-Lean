module

public import OSR.Heads.CoshIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.1.12 (e x)^m (a+b sinh(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.1.12 #17 -/
def rubi06_01_12Rule019SinhOfXPowerOverXClosedForm : CalculusRule where
  id := "integration.rubi06_01_12Rule019SinhOfXPowerOverXClosedForm"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 206636
  description := "RUBI 6.1.12 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:17" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#17"

/-- The heads `rubi06_01_12Rule019SinhOfXPowerOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule019SinhOfXPowerOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 6.1.12 #18 -/
def rubi06_01_12Rule020CoshOfXPowerOverXClosedForm : CalculusRule where
  id := "integration.rubi06_01_12Rule020CoshOfXPowerOverXClosedForm"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))]
  priority := 206637
  description := "RUBI 6.1.12 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:18" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#18"

/-- The heads `rubi06_01_12Rule020CoshOfXPowerOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 6.1.12 #18 for `d > 0` and `n` that is not an odd integer. -/
def rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .gt (.var "d") (.int 0),
    .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]
  priority := 206637
  description := "RUBI 6.1.12 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:18" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#18"

/-- The heads `rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate.heads : List HeadSemantics := rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads

end

end OSR.Rubi
