module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.7 F^(c (a+b x)) trig(d+e x)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.7 #42 -/
def rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated : CalculusRule where
  id := "integration.rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "n"))))]
  independent := ["F", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205719
  description := "RUBI 4.7.7 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:42" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#42"

/-- The heads `rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.7 #43 -/
def rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated : CalculusRule where
  id := "integration.rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "n"))))]
  independent := ["F", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205720
  description := "RUBI 4.7.7 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:43" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#43"

/-- The heads `rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.7 #44 -/
def rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting : CalculusRule where
  id := "integration.rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "m"))) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "m")) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "n")))))]
  independent := ["F", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205721
  description := "RUBI 4.7.7 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:44" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#44"

/-- The heads `rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
