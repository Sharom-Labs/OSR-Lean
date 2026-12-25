module

public import OSR.Heads.ExpIntegralE
public import OSR.Heads.LogIntegral
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.3 Exponential integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.3 #1 -/
def rubi08_03Rule001ExpIntegralEClosedForm : CalculusRule where
  id := "integration.rubi08_03Rule001ExpIntegralEClosedForm"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207903
  description := "RUBI 8.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:1" "8 Special functions/8.3 Exponential integral functions.m#1"

/-- The heads `rubi08_03Rule001ExpIntegralEClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule001ExpIntegralEClosedForm.heads : List HeadSemantics := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #1 for `n ≠ 0`. -/
def rubi08_03Rule001ExpIntegralEClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_03Rule001ExpIntegralEClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207903
  description := "RUBI 8.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:1" "8 Special functions/8.3 Exponential integral functions.m#1"

/-- The heads `rubi08_03Rule001ExpIntegralEClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule001ExpIntegralEClosedFormNondegenerate.heads : List HeadSemantics := rubi08_03Rule001ExpIntegralEClosedForm.heads

/-- RUBI 8.3 #2 -/
def rubi08_03Rule002XPowerTimesExpIntegralEReduction : CalculusRule where
  id := "integration.rubi08_03Rule002XPowerTimesExpIntegralEReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "m"))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "m") (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "n", "b"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207904
  description := "RUBI 8.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:2" "8 Special functions/8.3 Exponential integral functions.m#2"

/-- The heads `rubi08_03Rule002XPowerTimesExpIntegralEReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule002XPowerTimesExpIntegralEReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #4 -/
def rubi08_03Rule004XPowerTimesExpIntegralEReduction : CalculusRule where
  id := "integration.rubi08_03Rule004XPowerTimesExpIntegralEReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "n", "b"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0)]
  priority := 207906
  description := "RUBI 8.3 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:4" "8 Special functions/8.3 Exponential integral functions.m#4"

/-- The heads `rubi08_03Rule004XPowerTimesExpIntegralEReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule004XPowerTimesExpIntegralEReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #6 -/
def rubi08_03Rule006XPowerTimesExpIntegralEClosedForm : CalculusRule where
  id := "integration.rubi08_03Rule006XPowerTimesExpIntegralEClosedForm"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207908
  description := "RUBI 8.3 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:6" "8 Special functions/8.3 Exponential integral functions.m#6"

/-- The heads `rubi08_03Rule006XPowerTimesExpIntegralEClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads : List HeadSemantics := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #6 for `n` that is not `0`, `-1`, `-2`, …. -/
def rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .or (.gt (.var "n") (.int 0)) (.nint (.var "n"))]
  priority := 207908
  description := "RUBI 8.3 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:6" "8 Special functions/8.3 Exponential integral functions.m#6"

/-- The heads `rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate.heads : List HeadSemantics := rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads

/-- RUBI 8.3 #7 -/
def rubi08_03Rule007LinearPowerTimesExpIntegralEReduction : CalculusRule where
  id := "integration.rubi08_03Rule007LinearPowerTimesExpIntegralEReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.or (.or (.int (.var "m")) (.int (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.int (.var "m")) (.int (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.int (.var "m")) (.gt (.int 0) (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.int 0) (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.gt (.var "m") (.int 0)) (.int (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.gt (.var "m") (.int 0)) (.int (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207909
  description := "RUBI 8.3 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:7" "8 Special functions/8.3 Exponential integral functions.m#7"

/-- The heads `rubi08_03Rule007LinearPowerTimesExpIntegralEReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #7 for `n ≠ 0`. -/
def rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate : CalculusRule where
  id := "integration.rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.or (.or (.int (.var "m")) (.int (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.int (.var "m")) (.int (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.int (.var "m")) (.gt (.int 0) (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.int 0) (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.gt (.var "m") (.int 0)) (.int (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.gt (.var "m") (.int 0)) (.int (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207909
  description := "RUBI 8.3 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:7" "8 Special functions/8.3 Exponential integral functions.m#7"

/-- The heads `rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.heads : List HeadSemantics := rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads

/-- RUBI 8.3 #8 -/
def rubi08_03Rule008LinearPowerTimesExpIntegralEReduction : CalculusRule where
  id := "integration.rubi08_03Rule008LinearPowerTimesExpIntegralEReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.or (.int (.var "n")) (.gt (.int (-1)) (.var "m")),
    .or (.int (.var "n")) (.gt (.var "n") (.int 0)),
    .or (.gt (.var "n") (.int 0)) (.gt (.int (-1)) (.var "m")),
    .or (.gt (.var "n") (.int 0)) (.gt (.var "n") (.int 0)),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207910
  description := "RUBI 8.3 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:8" "8 Special functions/8.3 Exponential integral functions.m#8"

/-- The heads `rubi08_03Rule008LinearPowerTimesExpIntegralEReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #9 -/
def rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated : CalculusRule where
  id := "integration.rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207911
  description := "RUBI 8.3 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:9" "8 Special functions/8.3 Exponential integral functions.m#9"

/-- The heads `rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated.heads : List HeadSemantics := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #10 -/
def rubi08_03Rule010ExpIntegralEiClosedForm : CalculusRule where
  id := "integration.rubi08_03Rule010ExpIntegralEiClosedForm"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:10"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "b") (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207912
  description := "RUBI 8.3 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:10" "8 Special functions/8.3 Exponential integral functions.m#10"

/-- The heads `rubi08_03Rule010ExpIntegralEiClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule010ExpIntegralEiClosedForm.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #11 -/
def rubi08_03Rule011ExpIntegralEiOverXReduction : CalculusRule where
  id := "integration.rubi08_03Rule011ExpIntegralEiOverXReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.var "x")) (.app2 .add (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.int 1), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))])))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.int 1), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]
  priority := 207913
  description := "RUBI 8.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:11" "8 Special functions/8.3 Exponential integral functions.m#11"

/-- The heads `rubi08_03Rule011ExpIntegralEiOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule011ExpIntegralEiOverXReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralEi, OSR.Heads.expIntegralE]

/-- RUBI 8.3 #12 -/
def rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated : CalculusRule where
  id := "integration.rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207914
  description := "RUBI 8.3 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:12" "8 Special functions/8.3 Exponential integral functions.m#12"

/-- The heads `rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #13 -/
def rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction : CalculusRule where
  id := "integration.rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207915
  description := "RUBI 8.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:13" "8 Special functions/8.3 Exponential integral functions.m#13"

/-- The heads `rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #14 -/
def rubi08_03Rule014ExpIntegralEiSquaredReduction : CalculusRule where
  id := "integration.rubi08_03Rule014ExpIntegralEiSquaredReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:14"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207916
  description := "RUBI 8.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:14" "8 Special functions/8.3 Exponential integral functions.m#14"

/-- The heads `rubi08_03Rule014ExpIntegralEiSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule014ExpIntegralEiSquaredReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #15 -/
def rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction : CalculusRule where
  id := "integration.rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207917
  description := "RUBI 8.3 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:15" "8 Special functions/8.3 Exponential integral functions.m#15"

/-- The heads `rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #16 -/
def rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction : CalculusRule where
  id := "integration.rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))))]
  independent := ["m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207918
  description := "RUBI 8.3 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:16" "8 Special functions/8.3 Exponential integral functions.m#16"

/-- The heads `rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #17 -/
def rubi08_03Rule018ExpTimesExpIntegralEiReduction : CalculusRule where
  id := "integration.rubi08_03Rule018ExpTimesExpIntegralEiReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .add (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.var "d")) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207919
  description := "RUBI 8.3 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:17" "8 Special functions/8.3 Exponential integral functions.m#17"

/-- The heads `rubi08_03Rule018ExpTimesExpIntegralEiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule018ExpTimesExpIntegralEiReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #18 -/
def rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction : CalculusRule where
  id := "integration.rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.app2 .add (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207920
  description := "RUBI 8.3 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:18" "8 Special functions/8.3 Exponential integral functions.m#18"

/-- The heads `rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #19 -/
def rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction : CalculusRule where
  id := "integration.rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207921
  description := "RUBI 8.3 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:19" "8 Special functions/8.3 Exponential integral functions.m#19"

/-- The heads `rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #20 -/
def rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:20"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .exp (.app2 .mul (.var "a") (.var "d")))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207922
  description := "RUBI 8.3 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:20" "8 Special functions/8.3 Exponential integral functions.m#20"

/-- The heads `rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #21 -/
def rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedForm : CalculusRule where
  id := "integration.rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207923
  description := "RUBI 8.3 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:21" "8 Special functions/8.3 Exponential integral functions.m#21"

/-- The heads `rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #22 -/
def rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .exp (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))),
    (.app2 .mul (.var "e") (.var "x"))]
  priority := 207924
  description := "RUBI 8.3 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:22" "8 Special functions/8.3 Exponential integral functions.m#22"

/-- The heads `rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #22 for `m` that is not an integer. -/
def rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .exp (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .nint (.var "m")]
  priority := 207924
  description := "RUBI 8.3 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:22" "8 Special functions/8.3 Exponential integral functions.m#22"

/-- The heads `rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate.heads : List HeadSemantics := rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads

/-- RUBI 8.3 #22 for an integer `b d n`: only the branch cut of `ln(c x^n)` is left out. -/
def rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase : CalculusRule where
  id := "integration.rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .exp (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207924
  description := "RUBI 8.3 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:22" "8 Special functions/8.3 Exponential integral functions.m#22"

/-- The heads `rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase.heads : List HeadSemantics := rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads

/-- RUBI 8.3 #23 -/
def rubi08_03Rule024LogIntegralClosedForm : CalculusRule where
  id := "integration.rubi08_03Rule024LogIntegralClosedForm"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:23"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.int 2) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]))) (.pow (.var "b") (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207925
  description := "RUBI 8.3 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:23" "8 Special functions/8.3 Exponential integral functions.m#23"

/-- The heads `rubi08_03Rule024LogIntegralClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule024LogIntegralClosedForm.heads : List HeadSemantics := [OSR.Heads.expIntegralEi, OSR.Heads.logIntegral]

/-- RUBI 8.3 #24 -/
def rubi08_03Rule025LogIntegralOverXClosedForm : CalculusRule where
  id := "integration.rubi08_03Rule025LogIntegralOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.app2 .mul (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207926
  description := "RUBI 8.3 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:24" "8 Special functions/8.3 Exponential integral functions.m#24"

/-- The heads `rubi08_03Rule025LogIntegralOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule025LogIntegralOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.logIntegral]

/-- RUBI 8.3 #25 -/
def rubi08_03Rule026LogIntegralOverLinearUnevaluated : CalculusRule where
  id := "integration.rubi08_03Rule026LogIntegralOverLinearUnevaluated"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207927
  description := "RUBI 8.3 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:25" "8 Special functions/8.3 Exponential integral functions.m#25"

/-- The heads `rubi08_03Rule026LogIntegralOverLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule026LogIntegralOverLinearUnevaluated.heads : List HeadSemantics := [OSR.Heads.logIntegral]

/-- RUBI 8.3 #26 -/
def rubi08_03Rule027LinearPowerTimesLogIntegralReduction : CalculusRule where
  id := "integration.rubi08_03Rule027LinearPowerTimesLogIntegralReduction"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207928
  description := "RUBI 8.3 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.3 Exponential integral functions:26" "8 Special functions/8.3 Exponential integral functions.m#26"

/-- The heads `rubi08_03Rule027LinearPowerTimesLogIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_03Rule027LinearPowerTimesLogIntegralReduction.heads : List HeadSemantics := [OSR.Heads.logIntegral]

end

end OSR.Rubi
