module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.1.2: substitutions with absolute values in the factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.2 #36, with absolute values -/
def rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionRealForm : CalculusRule where
  id := "integration.rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionRealForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))))) (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))))) (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))))) (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))))) (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["g", "e", "f", "p", "a", "b", "m"]
  priority := 203907
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:36" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#36"
  description := "RUBI 4.1.1.2 #36, with absolute values"

/-- The heads `rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionRealForm.heads : List HeadSemantics := []

end OSR.Rubi
