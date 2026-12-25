module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.2.1: a real form with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.2.1 #38, with absolute values -/
def rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionRealForm : CalculusRule where
  id := "integration.rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionRealForm"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "x"))))) (.int 2)) (.int (-1)))) (.pow (.var "x") (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)]
  excluded := [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "e", "f", "m", "c", "d", "n"]
  priority := 205162
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:38" "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#38"
  description := "RUBI 4.5.2.1 #38, with absolute values"

/-- The heads `rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionRealForm.heads : List HeadSemantics := []

end OSR.Rubi
