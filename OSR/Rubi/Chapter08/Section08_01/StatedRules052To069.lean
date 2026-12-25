module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.1 Error functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.1 #52 -/
def rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedForm : CalculusRule where
  id := "integration.rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.1 Error functions:52"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207830
  description := "RUBI 8.1 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:52" "8 Special functions/8.1 Error functions.m#52"

/-- The heads `rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedForm.heads : List HeadSemantics := []

/-- RUBI 8.1 #68 -/
def rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:68"
  shape := .antiderivSubst; x := "x"
  body := (.fn "F" (.args [(.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))]))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "F" (.args [(.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["f", "a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207846
  description := "RUBI 8.1 #68"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:68" "8 Special functions/8.1 Error functions.m#68"

/-- The heads `rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 8.1 #69 -/
def rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:69"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.fn "F" (.args [(.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))])))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.fn "F" (.args [(.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["g", "h", "m", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "h")))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207847
  description := "RUBI 8.1 #69"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:69" "8 Special functions/8.1 Error functions.m#69"

/-- The heads `rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
