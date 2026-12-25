module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.7: forms for ℂ off the branch cuts of a factor taken out of the integral -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.7 #3, off a branch cut -/
def rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["b", "c", "e", "f", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 205345
  description := "RUBI 4.5.7 #3, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:3" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#3"

/-- The heads `rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.5.7 #5, off a branch cut -/
def rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["b", "c", "e", "f", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 205348
  description := "RUBI 4.5.7 #5, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:5" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#5"

/-- The heads `rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.5.7 #10, off a branch cut -/
def rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1))))]
  priority := 205359
  description := "RUBI 4.5.7 #10, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:10" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#10"

/-- The heads `rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.5.7 #14, off a branch cut -/
def rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1))))]
  priority := 205367
  description := "RUBI 4.5.7 #14, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:14" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#14"

/-- The heads `rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.5.7 #17, off a branch cut -/
def rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1))))]
  priority := 205373
  description := "RUBI 4.5.7 #17, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:17" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#17"

/-- The heads `rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
