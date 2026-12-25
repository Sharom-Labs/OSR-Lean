module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.7.9 Active hyperbolic functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.7.9 #21 -/
def rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated : CalculusRule where
  id := "integration.rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206913
  description := "RUBI 6.7.9 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:21" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#21"

/-- The heads `rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #22 -/
def rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated : CalculusRule where
  id := "integration.rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206914
  description := "RUBI 6.7.9 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:22" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#22"

/-- The heads `rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #35 -/
def rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated : CalculusRule where
  id := "integration.rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "p", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206927
  description := "RUBI 6.7.9 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:35" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#35"

/-- The heads `rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #36 -/
def rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated : CalculusRule where
  id := "integration.rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "p", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206928
  description := "RUBI 6.7.9 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:36" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#36"

/-- The heads `rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #37 -/
def rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206929
  description := "RUBI 6.7.9 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:37" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#37"

/-- The heads `rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #38 -/
def rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206930
  description := "RUBI 6.7.9 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:38" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#38"

/-- The heads `rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #39 -/
def rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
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
  priority := 206931
  description := "RUBI 6.7.9 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:39" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#39"

/-- The heads `rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #40 -/
def rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting : CalculusRule where
  id := "integration.rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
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
  priority := 206932
  description := "RUBI 6.7.9 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:40" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#40"

/-- The heads `rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #95 -/
def rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated : CalculusRule where
  id := "integration.rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:95"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .sinh (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n")))]
  independent := ["u0", "u1", "u2", "u3", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 206945
  description := "RUBI 6.7.9 #95"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:95" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#95"

/-- The heads `rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #96 -/
def rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated : CalculusRule where
  id := "integration.rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:96"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .cosh (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n")))]
  independent := ["u0", "u1", "u2", "u3", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 206946
  description := "RUBI 6.7.9 #96"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:96" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#96"

/-- The heads `rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #62 -/
def rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cosh (.var "k"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206956
  description := "RUBI 6.7.9 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:62" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#62"

/-- The heads `rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #63 -/
def rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app1 .cosh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206957
  description := "RUBI 6.7.9 #63"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:63" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#63"

/-- The heads `rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #64 -/
def rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app1 .sinh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206958
  description := "RUBI 6.7.9 #64"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:64" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#64"

/-- The heads `rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #65 -/
def rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sinh (.var "k"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206959
  description := "RUBI 6.7.9 #65"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:65" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#65"

/-- The heads `rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #66 -/
def rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.var "k")) (.var "I1")) (.app2 .mul (.app1 .sinh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206960
  description := "RUBI 6.7.9 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:66" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#66"

/-- The heads `rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #67 -/
def rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.var "k")) (.var "I1")) (.app2 .mul (.app1 .sinh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206961
  description := "RUBI 6.7.9 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:67" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#67"

/-- The heads `rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #68 -/
def rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .sinh (.var "k")) (.var "I1")) (.app2 .mul (.app1 .cosh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206962
  description := "RUBI 6.7.9 #68"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:68" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#68"

/-- The heads `rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #69 -/
def rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion : CalculusRule where
  id := "integration.rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .sinh (.var "k")) (.var "I1")) (.app2 .mul (.app1 .cosh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206963
  description := "RUBI 6.7.9 #69"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:69" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#69"

/-- The heads `rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads : List HeadSemantics := []

end

end OSR.Rubi
