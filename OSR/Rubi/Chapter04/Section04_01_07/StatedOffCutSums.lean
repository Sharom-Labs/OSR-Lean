module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.7: a power of a + b (c sin(e + f x) + d cos(e + f x))^2, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.7 #34, off the branch cut of the new base -/
def rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:34"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.var "a") (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.var "a") (.int (-1))))) (.var "p")))]
  independent := ["a", "b", "c", "e", "f", "d", "p"]
  conditions := [.or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.var "a") (.int (-1)))))]
  priority := 204446
  description := "RUBI 4.1.7 #34, off the branch cut of the new base"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:34" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#34"

/-- The heads `rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
