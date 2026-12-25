module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.9 Active trig functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.9 #23 -/
def rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated : CalculusRule where
  id := "integration.rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205794
  description := "RUBI 4.7.9 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:23" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#23"

/-- The heads `rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #24 -/
def rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated : CalculusRule where
  id := "integration.rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205795
  description := "RUBI 4.7.9 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:24" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#24"

/-- The heads `rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #33 -/
def rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated : CalculusRule where
  id := "integration.rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "p", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205804
  description := "RUBI 4.7.9 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:33" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#33"

/-- The heads `rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #34 -/
def rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated : CalculusRule where
  id := "integration.rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.fn "p" (.args [(.var "x")])))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.fn "p" (.args [(.var "x")])))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205805
  description := "RUBI 4.7.9 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:34" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#34"

/-- The heads `rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #35 -/
def rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205806
  description := "RUBI 4.7.9 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:35" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#35"

/-- The heads `rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #36 -/
def rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205807
  description := "RUBI 4.7.9 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:36" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#36"

/-- The heads `rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #37 -/
def rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "p", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205808
  description := "RUBI 4.7.9 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:37" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#37"

/-- The heads `rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #38 -/
def rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "p", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205809
  description := "RUBI 4.7.9 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:38" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#38"

/-- The heads `rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #103 -/
def rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:103"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .sin (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n")))]
  independent := ["u0", "u1", "u2", "u3", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 205822
  description := "RUBI 4.7.9 #103"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:103" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#103"

/-- The heads `rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #104 -/
def rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:104"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .cos (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n")))]
  independent := ["u0", "u1", "u2", "u3", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 205823
  description := "RUBI 4.7.9 #104"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:104" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#104"

/-- The heads `rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #60 -/
def rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.int (-1)) (.var "I1")) (.app2 .mul (.app1 .cos (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205833
  description := "RUBI 4.7.9 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:60" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#60"

/-- The heads `rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #61 -/
def rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.int (-1)) (.var "I1")) (.app2 .mul (.app1 .cos (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205834
  description := "RUBI 4.7.9 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:61" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#61"

/-- The heads `rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #62 -/
def rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app1 .sin (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205835
  description := "RUBI 4.7.9 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:62" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#62"

/-- The heads `rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #63 -/
def rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "k"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205836
  description := "RUBI 4.7.9 #63"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:63" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#63"

/-- The heads `rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #64 -/
def rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "k")) (.var "I1")) (.app2 .mul (.app1 .sin (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205837
  description := "RUBI 4.7.9 #64"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:64" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#64"

/-- The heads `rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #65 -/
def rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "k")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "k"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205838
  description := "RUBI 4.7.9 #65"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:65" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#65"

/-- The heads `rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #66 -/
def rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.var "k")) (.var "I1")) (.app2 .mul (.app1 .cos (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205839
  description := "RUBI 4.7.9 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:66" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#66"

/-- The heads `rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #67 -/
def rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion : CalculusRule where
  id := "integration.rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "k"))) (.var "I1")) (.app2 .mul (.app1 .cos (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205840
  description := "RUBI 4.7.9 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:67" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#67"

/-- The heads `rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads : List HeadSemantics := []

end

end OSR.Rubi
