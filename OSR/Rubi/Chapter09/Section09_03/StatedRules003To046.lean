module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.3 Miscellaneous integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.4 #3 -/
def rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "A", "B", "C"]
  priority := 208141
  description := "RUBI 9.4 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:3" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#3"

/-- The heads `rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.heads : List HeadSemantics := []

/-- RUBI 9.4 #4 -/
def rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated : CalculusRule where
  id := "integration.rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "A", "C"]
  priority := 208142
  description := "RUBI 9.4 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:4" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#4"

/-- The heads `rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 9.4 #7 -/
def rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting : CalculusRule where
  id := "integration.rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "u" (.args [(.var "x")])) (.var "n"))) (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.fn "w" (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.var "n"))) (.fn "v" (.args [(.var "x")])))) (.var "p"))) (.fn "w" (.args [(.var "x")]))))]
  independent := ["m", "a", "n", "p"]
  conditions := [.int (.var "p")]
  priority := 208150
  description := "RUBI 9.4 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:7" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#7"

/-- The heads `rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 9.3 #42 -/
def rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "r") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.var "m") (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "m"))))]
  independent := ["a", "r", "b", "s", "m"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "b") (.int 0),
    .ne (.var "s") (.var "r"),
    .or (.or (.int (.var "m")) (.or (.nint (.var "r")) (.nint (.var "s")))) (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "m")) (.or (.nint (.var "r")) (.nint (.var "s")))) (.int (.app2 .mul (.var "r") (.var "m")))]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))))))]
  priority := 208183
  description := "RUBI 9.3 #42"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:42" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#42"

/-- The heads `rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
