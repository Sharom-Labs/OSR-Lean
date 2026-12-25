module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.2.3 #25 -/
def rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["g", "e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .or (.or (.int (.var "m")) (.int (.var "m"))) (.int (.var "n")),
    .or (.or (.int (.var "m")) (.int (.var "m"))) (.int (.var "p")),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.var "n")),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.var "p")),
    .or (.or (.int (.var "n")) (.int (.var "m"))) (.int (.var "n")),
    .or (.or (.int (.var "n")) (.int (.var "m"))) (.int (.var "p")),
    .or (.or (.int (.var "n")) (.int (.var "p"))) (.int (.var "n")),
    .or (.or (.int (.var "n")) (.int (.var "p"))) (.int (.var "p")),
    .ne (.var "p") (.int 2)]
  priority := 204155
  description := "RUBI 4.1.2.3 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:25" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#25"

/-- The heads `rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
