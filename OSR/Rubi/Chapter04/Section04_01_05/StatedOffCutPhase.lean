module

public import OSR.Heads.Atan2
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.5: one cosine with a phase, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.5 #8, off the branch cut of the new base -/
def rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)) (.int (-1)))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "a"), (.var "b")]))))) (.var "n")))]
  independent := ["a", "c", "d", "b", "n"]
  conditions := [.defined (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "a"), (.var "b")])),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)) (.int (-1))))]
  priority := 204281
  description := "RUBI 4.1.5 #8, off the branch cut of the new base"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:8" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#8"

/-- The heads `rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.atan2]

end OSR.Rubi
