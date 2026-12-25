module

public import OSR.Heads.Atan2
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.6: a sum of a cosine and a sine as one cosine -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.6 #4, where Atan2(b, c) has a value -/
def rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined : CalculusRule where
  id := "integration.rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2)) (.app1 .cos (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "b"), (.var "c")]))))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "c"]
  conditions := [.defined (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "b"), (.var "c")]))]
  priority := 204320
  description := "RUBI 4.1.6 #4, where Atan2(b, c) has a value"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:4" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#4"

/-- The heads `rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined.heads : List HeadSemantics := [OSR.Heads.atan2]

end OSR.Rubi
