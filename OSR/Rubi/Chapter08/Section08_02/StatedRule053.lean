module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.2 Fresnel integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.2 #53 -/
def rubi08_02Rule053FunctionOfLinearInLogOfXPowerOverXClosedForm : CalculusRule where
  id := "integration.rubi08_02Rule053FunctionOfLinearInLogOfXPowerOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:53"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207900
  description := "RUBI 8.2 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:53" "8 Special functions/8.2 Fresnel integral functions.m#53"

/-- The heads `rubi08_02Rule053FunctionOfLinearInLogOfXPowerOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule053FunctionOfLinearInLogOfXPowerOverXClosedForm.heads : List HeadSemantics := []

end

end OSR.Rubi
