module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.2 Tangent normalization rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.2 #1 -/
def rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205462
  description := "RUBI 4.7.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:1" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#1"

/-- The heads `rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #2 -/
def rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205463
  description := "RUBI 4.7.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:2" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#2"

/-- The heads `rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #3 -/
def rubi04_07_02Rule003FunctionTimesCotPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule003FunctionTimesCotPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := []
  priority := 205464
  description := "RUBI 4.7.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:3" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#3"

/-- The heads `rubi04_07_02Rule003FunctionTimesCotPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule003FunctionTimesCotPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #4 -/
def rubi04_07_02Rule004FunctionTimesTanPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule004FunctionTimesTanPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := []
  priority := 205465
  description := "RUBI 4.7.2 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:4" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#4"

/-- The heads `rubi04_07_02Rule004FunctionTimesTanPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule004FunctionTimesTanPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #5 -/
def rubi04_07_02Rule005FunctionTimesTanPowerTimesLinearInCotRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule005FunctionTimesTanPowerTimesLinearInCotRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.var "c") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  independent := ["c", "a", "b", "n", "A", "B"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205466
  description := "RUBI 4.7.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:5" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#5"

/-- The heads `rubi04_07_02Rule005FunctionTimesTanPowerTimesLinearInCotRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule005FunctionTimesTanPowerTimesLinearInCotRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #6 -/
def rubi04_07_02Rule006FunctionTimesCotPowerTimesLinearInTanRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule006FunctionTimesCotPowerTimesLinearInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.var "c") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  independent := ["c", "a", "b", "n", "A", "B"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205467
  description := "RUBI 4.7.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:6" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#6"

/-- The heads `rubi04_07_02Rule006FunctionTimesCotPowerTimesLinearInTanRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule006FunctionTimesCotPowerTimesLinearInTanRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #7 -/
def rubi04_07_02Rule007FunctionTimesLinearInCotRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule007FunctionTimesLinearInCotRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205468
  description := "RUBI 4.7.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:7" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#7"

/-- The heads `rubi04_07_02Rule007FunctionTimesLinearInCotRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule007FunctionTimesLinearInCotRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #8 -/
def rubi04_07_02Rule008FunctionTimesLinearInTanRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule008FunctionTimesLinearInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205469
  description := "RUBI 4.7.2 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:8" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#8"

/-- The heads `rubi04_07_02Rule008FunctionTimesLinearInTanRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule008FunctionTimesLinearInTanRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #9 -/
def rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "B", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205470
  description := "RUBI 4.7.2 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:9" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#9"

/-- The heads `rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #10 -/
def rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "B", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205471
  description := "RUBI 4.7.2 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:10" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#10"

/-- The heads `rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #11 -/
def rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205472
  description := "RUBI 4.7.2 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:11" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#11"

/-- The heads `rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #12 -/
def rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205473
  description := "RUBI 4.7.2 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:12" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#12"

/-- The heads `rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #13 -/
def rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205474
  description := "RUBI 4.7.2 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:13" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#13"

/-- The heads `rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #14 -/
def rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205475
  description := "RUBI 4.7.2 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:14" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#14"

/-- The heads `rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #15 -/
def rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "C", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205476
  description := "RUBI 4.7.2 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:15" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#15"

/-- The heads `rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #16 -/
def rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "C", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205477
  description := "RUBI 4.7.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:16" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#16"

/-- The heads `rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #17 -/
def rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "A") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "B") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205478
  description := "RUBI 4.7.2 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:17" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#17"

/-- The heads `rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #18 -/
def rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .mul (.var "B") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n1")))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n2")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["A", "a", "b", "n", "B", "n1", "C", "n2"]
  conditions := [.eq (.var "n1") (.app2 .add (.var "n") (.int 1)),
    .eq (.var "n2") (.app2 .add (.var "n") (.int 2)),
    .ne (.var "A") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "n1") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "n2") (.int 0)]
  priority := 205479
  description := "RUBI 4.7.2 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:18" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#18"

/-- The heads `rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #19 -/
def rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting : CalculusRule where
  id := "integration.rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .mul (.var "B") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n1")))) (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n2")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["A", "a", "b", "n", "B", "n1", "C", "n2"]
  conditions := [.eq (.var "n1") (.app2 .add (.var "n") (.int 1)),
    .eq (.var "n2") (.app2 .add (.var "n") (.int 2)),
    .ne (.var "A") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "n1") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "n2") (.int 0)]
  priority := 205480
  description := "RUBI 4.7.2 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:19" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#19"

/-- The heads `rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
