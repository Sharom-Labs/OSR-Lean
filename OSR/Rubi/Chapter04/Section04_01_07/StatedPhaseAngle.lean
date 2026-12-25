module

public import OSR.Heads.Atan2
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.7: a sum of a sine and a cosine as one sine -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.7 #33, where Atan2(c, d) has a value -/
def rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined : CalculusRule where
  id := "integration.rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:33"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 2)) (.app1 .sin (.app2 .add (.app2 .add (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "c"), (.var "d")])) (.var "e")) (.app2 .mul (.var "f") (.var "x"))))) (.int 2)))) (.var "p")))]
  independent := ["a", "b", "c", "e", "f", "d", "p"]
  conditions := [.defined (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "c"), (.var "d")]))]
  priority := 204445
  description := "RUBI 4.1.7 #33, where Atan2(c, d) has a value"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:33" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#33"

/-- The heads `rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined.heads : List HeadSemantics := [OSR.Heads.atan2]

end OSR.Rubi
