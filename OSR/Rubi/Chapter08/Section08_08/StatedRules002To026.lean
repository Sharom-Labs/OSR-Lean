module

public import OSR.Heads.PolyLog
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.8 Polylogarithm function: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.8 #1 -/
def rubi08_08Rule002PolylogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_08Rule002PolylogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:1"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.var "q")) (.var "I1")))
  integrals := [("I1", (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))]
  independent := ["n", "a", "b", "p", "q"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208016
  description := "RUBI 8.8 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:1" "8 Special functions/8.8 Polylogarithm function.m#1"

/-- The heads `rubi08_08Rule002PolylogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule002PolylogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #2 -/
def rubi08_08Rule003PolylogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_08Rule003PolylogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:2"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))]
  independent := ["n", "a", "b", "p", "q"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208017
  description := "RUBI 8.8 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:2" "8 Special functions/8.8 Polylogarithm function.m#2"

/-- The heads `rubi08_08Rule003PolylogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule003PolylogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #3 -/
def rubi08_08Rule004PolylogOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_08Rule004PolylogOfXPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:3"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))
  result := (.var "I1")
  integrals := [("I1", (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))]
  independent := ["n", "a", "b", "p", "q"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208018
  description := "RUBI 8.8 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:3" "8 Special functions/8.8 Polylogarithm function.m#3"

/-- The heads `rubi08_08Rule004PolylogOfXPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule004PolylogOfXPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #4 -/
def rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm : CalculusRule where
  id := "integration.rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.pow (.app2 .mul (.var "e") (.var "p")) (.int (-1))))
  independent := ["n", "c", "a", "b", "p", "d", "e"]
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e")),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 208019
  description := "RUBI 8.8 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:4" "8 Special functions/8.8 Polylogarithm function.m#4"

/-- The heads `rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #5 -/
def rubi08_08Rule006PolylogOfXPowerOverXClosedForm : CalculusRule where
  id := "integration.rubi08_08Rule006PolylogOfXPowerOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1))))
  independent := ["n", "a", "b", "p", "q"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208020
  description := "RUBI 8.8 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:5" "8 Special functions/8.8 Polylogarithm function.m#5"

/-- The heads `rubi08_08Rule006PolylogOfXPowerOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule006PolylogOfXPowerOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #6 -/
def rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.var "q")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))))]
  independent := ["d", "m", "n", "a", "b", "p", "q"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208021
  description := "RUBI 8.8 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:6" "8 Special functions/8.8 Polylogarithm function.m#6"

/-- The heads `rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #7 -/
def rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "p")) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))))]
  independent := ["d", "m", "n", "a", "b", "p", "q"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208022
  description := "RUBI 8.8 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:7" "8 Special functions/8.8 Polylogarithm function.m#7"

/-- The heads `rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #8 -/
def rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))))]
  independent := ["d", "m", "n", "a", "b", "p", "q"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208023
  description := "RUBI 8.8 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:8" "8 Special functions/8.8 Polylogarithm function.m#8"

/-- The heads `rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #9 -/
def rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction : CalculusRule where
  id := "integration.rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.var "r")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.fn "p" (.args [(.var "x")])))) (.var "q")))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.var "r")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.fn "p" (.args [(.var "x")])))) (.var "q")))]))) (.pow (.app2 .mul (.fn "p" (.args [(.var "x")])) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "r")) (.pow (.app2 .mul (.fn "p" (.args [(.var "x")])) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.fn "p" (.args [(.var "x")])))) (.var "q")))]))) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "m", "r", "n", "a", "b", "q"]
  conditions := [.gt (.var "r") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208024
  description := "RUBI 8.8 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:9" "8 Special functions/8.8 Polylogarithm function.m#9"

/-- The heads `rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #10 -/
def rubi08_08Rule011PolylogOfLinearPowerReduction : CalculusRule where
  id := "integration.rubi08_08Rule011PolylogOfLinearPowerReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:10"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "a") (.var "p")) (.var "I2")))
  integrals := [("I1", (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["n", "c", "a", "b", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208025
  description := "RUBI 8.8 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:10" "8 Special functions/8.8 Polylogarithm function.m#10"

/-- The heads `rubi08_08Rule011PolylogOfLinearPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule011PolylogOfLinearPowerReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #11 -/
def rubi08_08Rule012PolylogOfLinearOverLinearReduction : CalculusRule where
  id := "integration.rubi08_08Rule012PolylogOfLinearOverLinearReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "a", "b", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.var "e")) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 208026
  description := "RUBI 8.8 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:11" "8 Special functions/8.8 Polylogarithm function.m#11"

/-- The heads `rubi08_08Rule012PolylogOfLinearOverLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule012PolylogOfLinearOverLinearReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #12 -/
def rubi08_08Rule013PolylogOfLinearOverLinearReduction : CalculusRule where
  id := "integration.rubi08_08Rule013PolylogOfLinearOverLinearReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "a", "b", "d", "e"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]
  priority := 208027
  description := "RUBI 8.8 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:12" "8 Special functions/8.8 Polylogarithm function.m#12"

/-- The heads `rubi08_08Rule013PolylogOfLinearOverLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule013PolylogOfLinearOverLinearReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #13 -/
def rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction : CalculusRule where
  id := "integration.rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["d", "e", "m", "c", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 208028
  description := "RUBI 8.8 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:13" "8 Special functions/8.8 Polylogarithm function.m#13"

/-- The heads `rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #14 -/
def rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction : CalculusRule where
  id := "integration.rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "b") (.var "m"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.app2 .mul (.app2 .add (.pow (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))]
  independent := ["m", "n", "c", "a", "b", "p"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208029
  description := "RUBI 8.8 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:14" "8 Special functions/8.8 Polylogarithm function.m#14"

/-- The heads `rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #14 for `a ≠ 0`. -/
def rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "b") (.var "m"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.app2 .mul (.app2 .add (.pow (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))]
  independent := ["m", "n", "c", "a", "b", "p"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 208029
  description := "RUBI 8.8 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:14" "8 Special functions/8.8 Polylogarithm function.m#14"

/-- The heads `rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.heads : List HeadSemantics := rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction.heads

/-- RUBI 8.8 #15 -/
def rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction : CalculusRule where
  id := "integration.rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.app2 .mul (.var "b") (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))))]
  independent := ["g", "h", "f", "d", "e", "n", "c", "a", "b"]
  conditions := [.ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 208030
  description := "RUBI 8.8 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:15" "8 Special functions/8.8 Polylogarithm function.m#15"

/-- The heads `rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #16 -/
def rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm : CalculusRule where
  id := "integration.rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x")))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))])) (.int 2))) (.pow (.int 2) (.int (-1))))
  independent := ["e", "c"]
  conditions := [.eq (.app2 .add (.var "c") (.var "e")) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 208031
  description := "RUBI 8.8 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:16" "8 Special functions/8.8 Polylogarithm function.m#16"

/-- The heads `rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #17 -/
def rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion : CalculusRule where
  id := "integration.rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x")))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "g") (.var "I1")) (.app2 .mul (.var "h") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))])) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x")))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))) (.pow (.var "x") (.int (-1)))))]
  independent := ["g", "h", "e", "c"]
  conditions := [.eq (.app2 .add (.var "c") (.var "e")) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 208032
  description := "RUBI 8.8 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:17" "8 Special functions/8.8 Polylogarithm function.m#17"

/-- The heads `rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #18 -/
def rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction : CalculusRule where
  id := "integration.rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))))]
  independent := ["m", "g", "h", "f", "d", "e", "n", "c", "a", "b"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 208033
  description := "RUBI 8.8 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:18" "8 Special functions/8.8 Polylogarithm function.m#18"

/-- The heads `rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #23 -/
def rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts : CalculusRule where
  id := "integration.rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:23"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "I1") (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.app2 .mul (.var "b") (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")) (.var "n")) (.var "I3")))
  integrals := [("I1", (.fn "Px" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))),
    ("I3", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))))]
  independent := ["g", "h", "f", "d", "e", "n", "c", "a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 208034
  description := "RUBI 8.8 #23"
  provenance := migratedListProvenance "rubi:8 Special functions/8.8 Polylogarithm function:23" "8 Special functions/8.8 Polylogarithm function.m#23"

/-- The heads `rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polyLog]

/-- RUBI 8.8 #19 -/
def rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion : CalculusRule where
  id := "integration.rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))])) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x")))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.fn "Px" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))]))) (.pow (.var "x") (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))))))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))))]
  independent := ["m", "g", "h", "e", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .eq (.app2 .add (.var "c") (.var "e")) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))])) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 208035
  description := "RUBI 8.8 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:19" "8 Special functions/8.8 Polylogarithm function.m#19"

/-- The heads `rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, OSR.Heads.polyLog]

/-- RUBI 8.8 #24 -/
def rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts : CalculusRule where
  id := "integration.rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:24"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "I1") (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.app2 .mul (.var "b") (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")) (.var "n")) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")])))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))),
    ("I3", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))))]
  independent := ["m", "g", "h", "f", "d", "e", "n", "c", "a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 208036
  description := "RUBI 8.8 #24"
  provenance := migratedListProvenance "rubi:8 Special functions/8.8 Polylogarithm function:24" "8 Special functions/8.8 Polylogarithm function.m#24"

/-- The heads `rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polyLog]

/-- RUBI 8.8 #20 -/
def rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated : CalculusRule where
  id := "integration.rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))))]
  independent := ["m", "g", "h", "f", "d", "e", "n", "c", "a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208037
  description := "RUBI 8.8 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:20" "8 Special functions/8.8 Polylogarithm function.m#20"

/-- The heads `rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polyLog]

/-- RUBI 8.8 #21 -/
def rubi08_08Rule025PolylogOfExpPowerClosedForm : CalculusRule where
  id := "integration.rubi08_08Rule025PolylogOfExpPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:21"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))]))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))])) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["n", "d", "F", "c", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 208038
  description := "RUBI 8.8 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:21" "8 Special functions/8.8 Polylogarithm function.m#21"

/-- The heads `rubi08_08Rule025PolylogOfExpPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule025PolylogOfExpPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 8.8 #22 -/
def rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction : CalculusRule where
  id := "integration.rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))]))))]
  independent := ["e", "f", "m", "n", "d", "F", "c", "a", "b", "p"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 208039
  description := "RUBI 8.8 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:22" "8 Special functions/8.8 Polylogarithm function.m#22"

/-- The heads `rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

end

end OSR.Rubi
