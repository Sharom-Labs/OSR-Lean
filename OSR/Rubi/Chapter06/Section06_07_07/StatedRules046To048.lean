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

/-- RUBI 6.7.7 #40 -/
def rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated : CalculusRule where
  id := "integration.rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "n"))))]
  independent := ["F", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206838
  description := "RUBI 6.7.7 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:40" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#40"

/-- The heads `rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.7 #41 -/
def rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated : CalculusRule where
  id := "integration.rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "n"))))]
  independent := ["F", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206839
  description := "RUBI 6.7.7 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:41" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#41"

/-- The heads `rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.7 #42 -/
def rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting : CalculusRule where
  id := "integration.rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "m"))) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "m")) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "n")))))]
  independent := ["F", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206840
  description := "RUBI 6.7.7 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:42" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#42"

/-- The heads `rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
