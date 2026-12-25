module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.2.1 (a+b sin)^m (c+d sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.2.1 #81 -/
def rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting : CalculusRule where
  id := "integration.rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "b")) (.int (-1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "b")) (.int (-1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "d"]
  conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0)]
  priority := 204017
  description := "RUBI 4.1.2.1 #81"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:81" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#81"

/-- The heads `rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
