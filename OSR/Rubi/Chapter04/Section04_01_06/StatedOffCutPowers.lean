module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.6: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.6 #48, off a branch cut -/
def rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))]
  independent := ["d", "e", "n", "a", "b", "c"]
  conditions := [.or (.ne (.var "a") (.int 0)) (.ne (.var "c") (.int 0)),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  priority := 204368
  description := "RUBI 4.1.6 #48, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:48" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#48"

/-- The heads `rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.6 #49, off a branch cut -/
def rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))]
  independent := ["d", "e", "n", "a", "b", "c"]
  conditions := [.or (.ne (.var "c") (.int 0)) (.ne (.var "a") (.int 0)),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  priority := 204369
  description := "RUBI 4.1.6 #49, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:49" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#49"

/-- The heads `rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.6 #52, off a branch cut -/
def rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))))]
  independent := ["d", "e", "n", "a", "b", "c", "m"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "c") (.int 0)),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  priority := 204372
  description := "RUBI 4.1.6 #52, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:52" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#52"

/-- The heads `rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.6 #53, off a branch cut -/
def rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))))]
  independent := ["d", "e", "n", "a", "b", "c", "m"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "a") (.int 0)),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  priority := 204373
  description := "RUBI 4.1.6 #53, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:53" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#53"

/-- The heads `rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
