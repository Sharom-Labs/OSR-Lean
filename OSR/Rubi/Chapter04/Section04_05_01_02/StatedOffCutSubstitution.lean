module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.1.2: substitution rules for ℂ off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.2 #20, off a branch cut -/
def rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))),
    (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 19670
  description := "RUBI 4.5.1.2 #20, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:20" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#20"

/-- The heads `rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.5.1.2 #41, off a branch cut -/
def rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:41"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "e", "f", "m", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))),
    (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 205048
  description := "RUBI 4.5.1.2 #41, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:41" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#41"

/-- The heads `rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.5.1.2 #48, off a branch cut -/
def rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "x"))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["e", "f", "a", "b", "m"]
  conditions := [.ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 205055
  description := "RUBI 4.5.1.2 #48, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:48" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#48"

/-- The heads `rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
