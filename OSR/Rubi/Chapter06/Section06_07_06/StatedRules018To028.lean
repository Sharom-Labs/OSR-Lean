module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.7.6 #15 -/
def rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated : CalculusRule where
  id := "integration.rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))])) (.var "p"))))]
  independent := ["u0", "u1", "m", "w0", "w1", "n", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206783
  description := "RUBI 6.7.6 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:15" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#15"

/-- The heads `rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.6 #25 -/
def rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting : CalculusRule where
  id := "integration.rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "p"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q"))) (.pow (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))])) (.var "p"))))]
  independent := ["e", "f", "m", "a", "b", "p", "c", "d", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 206793
  description := "RUBI 6.7.6 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:25" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#25"

/-- The heads `rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
