module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.9 Active trig functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.9 #53 -/
def rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated : CalculusRule where
  id := "integration.rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205826
  description := "RUBI 4.7.9 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:53" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#53"

/-- The heads `rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #54 -/
def rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated : CalculusRule where
  id := "integration.rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205827
  description := "RUBI 4.7.9 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:54" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#54"

/-- The heads `rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #55 -/
def rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205828
  description := "RUBI 4.7.9 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:55" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#55"

/-- The heads `rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #56 -/
def rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205829
  description := "RUBI 4.7.9 #56"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:56" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#56"

/-- The heads `rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #58 -/
def rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated : CalculusRule where
  id := "integration.rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205831
  description := "RUBI 4.7.9 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:58" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#58"

/-- The heads `rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #59 -/
def rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205832
  description := "RUBI 4.7.9 #59"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:59" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#59"

/-- The heads `rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
