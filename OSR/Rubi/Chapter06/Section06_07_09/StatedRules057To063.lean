module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.7.9 Active hyperbolic functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.7.9 #55 -/
def rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated : CalculusRule where
  id := "integration.rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sinh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sinh (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206949
  description := "RUBI 6.7.9 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:55" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#55"

/-- The heads `rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #56 -/
def rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated : CalculusRule where
  id := "integration.rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206950
  description := "RUBI 6.7.9 #56"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:56" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#56"

/-- The heads `rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #57 -/
def rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .sinh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sinh (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206951
  description := "RUBI 6.7.9 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:57" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#57"

/-- The heads `rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #58 -/
def rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206952
  description := "RUBI 6.7.9 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:58" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#58"

/-- The heads `rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #60 -/
def rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated : CalculusRule where
  id := "integration.rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206954
  description := "RUBI 6.7.9 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:60" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#60"

/-- The heads `rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #61 -/
def rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206955
  description := "RUBI 6.7.9 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:61" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#61"

/-- The heads `rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
