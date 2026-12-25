module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.1.3: substitutions with absolute values in the factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.3 #15, with absolute values -/
def rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionRealForm : CalculusRule where
  id := "integration.rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionRealForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))) (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.pow (.app1 .abs (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "p") (.int 1))) (.pow (.var "x") (.int (-1)))) (.pow (.app2 .add (.var "a") (.var "x")) (.var "m"))) (.pow (.pow (.app1 .abs (.app2 .add (.var "a") (.var "x"))) (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.pow (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "x")))) (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["g", "e", "f", "p", "a", "b", "m"]
  priority := 203923
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:15" "4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m.m#15"
  description := "RUBI 4.1.1.3 #15, with absolute values"

/-- The heads `rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionRealForm.heads : List HeadSemantics := []

end OSR.Rubi
