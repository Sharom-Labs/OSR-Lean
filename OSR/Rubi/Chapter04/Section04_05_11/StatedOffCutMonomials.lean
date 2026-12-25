module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.11: powers of e x and x, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.11 #13, off the branch cut of the power of x -/
def rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))]
  offCutComplex := [(.var "x")]
  priority := 205430
  description := "RUBI 4.5.11 #13, off the branch cut of the power of x"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:13" "4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p.m#13"

/-- The heads `rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.5.11 #14, off the branch cut of the power of x -/
def rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))]
  offCutComplex := [(.var "x")]
  priority := 205431
  description := "RUBI 4.5.11 #14, off the branch cut of the power of x"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:14" "4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p.m#14"

/-- The heads `rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
