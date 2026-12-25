module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.7.7 F^(c (a+b x)) hyper(d+e x)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.7.7 #34 -/
def rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated : CalculusRule where
  id := "integration.rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.fn "G" (.args [(.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.fn "G" (.args [(.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))])) (.var "n"))))]
  independent := ["F", "c", "u0", "u1", "v0", "v1", "n"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206830
  description := "RUBI 6.7.7 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:34" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#34"

/-- The heads `rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.7 #39 -/
def rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting : CalculusRule where
  id := "integration.rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "G" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "m"))) (.pow (.fn "H" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.pow (.fn "G" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "m")) (.pow (.fn "H" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "n")))))]
  independent := ["F", "c", "a", "b", "d", "e", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206837
  description := "RUBI 6.7.7 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:39" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#39"

/-- The heads `rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
