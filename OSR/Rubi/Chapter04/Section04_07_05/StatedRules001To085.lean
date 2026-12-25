module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.5 Inert trig functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 4.7.5 #1 -/
def rubi04_07_05Rule001SinPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule001SinPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205555
  description := "Rubi 4.17.3.0 4.7.5 #1"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#1"

/-- The heads `rubi04_07_05Rule001SinPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule001SinPowerSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #2 -/
def rubi04_07_05Rule002CosPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule002CosPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app1 .arctan (.pow (.var "x") (.int (-1))))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arctan (.pow (.var "x") (.int (-1)))))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205556
  description := "Rubi 4.17.3.0 4.7.5 #2"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#2"

/-- The heads `rubi04_07_05Rule002CosPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule002CosPowerSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #3 -/
def rubi04_07_05Rule003SinPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule003SinPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:3"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205557
  description := "Rubi 4.17.3.0 4.7.5 #3"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#3"

/-- The heads `rubi04_07_05Rule003SinPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule003SinPowerSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #4 -/
def rubi04_07_05Rule004CosPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule004CosPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:4"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205558
  description := "Rubi 4.17.3.0 4.7.5 #4"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#4"

/-- The heads `rubi04_07_05Rule004CosPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule004CosPowerSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #5 -/
def rubi04_07_05Rule005SinPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule005SinPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:5"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arccos (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app1 .arccos (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205559
  description := "Rubi 4.17.3.0 4.7.5 #5"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#5"

/-- The heads `rubi04_07_05Rule005SinPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule005SinPowerSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #6 -/
def rubi04_07_05Rule006CosPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule006CosPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app1 .arcsin (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arcsin (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205560
  description := "Rubi 4.17.3.0 4.7.5 #6"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#6"

/-- The heads `rubi04_07_05Rule006CosPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule006CosPowerSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #7 -/
def rubi04_07_05Rule007SinPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule007SinPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:7"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "m")) (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205561
  description := "Rubi 4.17.3.0 4.7.5 #7"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#7"

/-- The heads `rubi04_07_05Rule007SinPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule007SinPowerSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #8 -/
def rubi04_07_05Rule008CosPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule008CosPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:8"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "m")) (.app1 .arctan (.pow (.var "x") (.int (-1))))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app1 .arctan (.pow (.var "x") (.int (-1)))))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .cot (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205562
  description := "Rubi 4.17.3.0 4.7.5 #8"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#8"

/-- The heads `rubi04_07_05Rule008CosPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule008CosPowerSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #9 -/
def rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205563
  description := "Rubi 4.17.3.0 4.7.5 #9"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#9"

/-- The heads `rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #10 -/
def rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arcsin (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arcsin (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205564
  description := "Rubi 4.17.3.0 4.7.5 #10"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#10"

/-- The heads `rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #11 -/
def rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:11"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "m")) (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.var "m"),
    .int (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205565
  description := "Rubi 4.17.3.0 4.7.5 #11"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#11"

/-- The heads `rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #3 -/
def rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["a", "b", "d", "e", "c", "p"]
  conditions := [.eq (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "c"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205615
  description := "RUBI 4.7.5 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:3" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#3"

/-- The heads `rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #4 -/
def rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["a", "b", "d", "e", "c", "p"]
  conditions := [.eq (.app2 .add (.var "b") (.var "c")) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205616
  description := "RUBI 4.7.5 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:4" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#4"

/-- The heads `rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #5 -/
def rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["a", "b", "d", "e", "c", "p"]
  conditions := [.eq (.app2 .add (.var "b") (.var "c")) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205617
  description := "RUBI 4.7.5 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:5" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#5"

/-- The heads `rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #6 -/
def rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))) (.var "p"))))]
  independent := ["a", "c", "d", "n", "b", "p"]
  conditions := [.int (.var "n"),
    .int (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205626
  description := "RUBI 4.7.5 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:6" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#6"

/-- The heads `rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #7 -/
def rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.app2 .mul (.var "b") (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))) (.var "p"))))]
  independent := ["a", "c", "d", "n", "b", "p"]
  conditions := [.int (.var "n"),
    .int (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205627
  description := "RUBI 4.7.5 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:7" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#7"

/-- The heads `rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #11 -/
def rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))))]
  independent := ["a", "c", "d", "b", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205631
  description := "RUBI 4.7.5 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:11" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#11"

/-- The heads `rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #67 -/
def rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))))]
  independent := ["a", "p"]
  conditions := [.nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "a") (.int 0)]
  priority := 205633
  description := "RUBI 4.7.5 #67"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:67" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#67"

/-- The heads `rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #68 -/
def rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))))]
  independent := ["m", "p"]
  conditions := [.nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "m") (.int 0)]
  priority := 205634
  description := "RUBI 4.7.5 #68"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:68" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#68"

/-- The heads `rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #69 -/
def rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["m", "n", "p"]
  conditions := [.nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205635
  description := "RUBI 4.7.5 #69"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:69" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#69"

/-- The heads `rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #70 -/
def rubi04_07_05Rule082FunctionUnevaluated : CalculusRule where
  id := "integration.rubi04_07_05Rule082FunctionUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:70"
  shape := .antiderivRec; x := "x"
  body := (.fn "u" (.args [(.var "x")]))
  result := (.var "I1")
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  priority := 205636
  description := "RUBI 4.7.5 #70"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:70" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#70"

/-- The heads `rubi04_07_05Rule082FunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule082FunctionUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #71 -/
def rubi04_07_05Rule085FunctionUnevaluated : CalculusRule where
  id := "integration.rubi04_07_05Rule085FunctionUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:71"
  shape := .antiderivRec; x := "x"
  body := (.fn "u" (.args [(.var "x")]))
  result := (.var "I1")
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  priority := 205638
  description := "RUBI 4.7.5 #71"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:71" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#71"

/-- The heads `rubi04_07_05Rule085FunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule085FunctionUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
