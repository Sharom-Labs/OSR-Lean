module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.12: the substitution 1/x, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #57, off the branch cut of the power of x -/
def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "n")]
  offCutComplex := [(.pow (.var "x") (.int (-1)))]
  priority := 204621
  description := "RUBI 4.1.12 #57, off the branch cut of the power of x"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:57" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#57"

/-- The heads `rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #58, off the branch cut of the power of x -/
def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:58"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "n")]
  offCutComplex := [(.pow (.var "x") (.int (-1)))]
  priority := 204622
  description := "RUBI 4.1.12 #58, off the branch cut of the power of x"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:58" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#58"

/-- The heads `rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
