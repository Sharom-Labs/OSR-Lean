module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.1.1: a real form with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.1 #12, with absolute values -/
def rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionRealForm : CalculusRule where
  id := "integration.rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionRealForm"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:12"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "x"))))) (.int 2)) (.int (-1)))) (.pow (.var "x") (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d", "n"]
  priority := 204999
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:12" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#12"
  description := "RUBI 4.5.1.1 #12, with absolute values"

/-- The heads `rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionRealForm.heads : List HeadSemantics := []

end OSR.Rubi
