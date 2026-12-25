module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.2.1: the conjugate a - b sin(e + f x) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.2.1 #91, where a - b sin(e + f x) is not 0 -/
def rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero : CalculusRule where
  id := "integration.rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:91"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.int (-1)) (.var "m")))) (.pow (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.app2 .mul (.int (-1)) (.var "m"))) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "m", "d", "n"]
  conditions := [.int (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 204027
  description := "RUBI 4.1.2.1 #91, where a - b sin(e + f x) is not 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:91" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#91"

/-- The heads `rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.heads : List HeadSemantics := []

end OSR.Rubi
