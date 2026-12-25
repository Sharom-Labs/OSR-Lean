module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.1.6 Miscellaneous inverse sine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.1.6 #34 -/
def rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.app1 .arcsin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app1 .sin (.var "x")) (.pow (.var "b") (.int (-1)))))])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app1 .cos (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["f", "c", "a", "b", "n"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 206105
  description := "RUBI 5.1.6 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:34" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#34"

/-- The heads `rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.1.6 #35 -/
def rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:35"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.app1 .arccos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app1 .cos (.var "x")) (.pow (.var "b") (.int (-1)))))])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app1 .sin (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["f", "c", "a", "b", "n"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 206106
  description := "RUBI 5.1.6 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:35" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#35"

/-- The heads `rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
