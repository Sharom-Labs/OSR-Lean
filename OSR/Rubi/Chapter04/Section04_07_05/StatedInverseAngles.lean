module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 4.7.5: substitutions that turn m (c + d x) into m arctan(y), m arcsin(y), or m arccos(y) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 4.7.5 #1, without the points where the substitution has no value -/
def rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))]
  priority := 205555
  description := "Rubi 4.17.3.0 4.7.5 #1, without the points where the substitution has no value"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#1"

/-- The heads `rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #2, without the points where the substitution has no value -/
def rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app1 .arctan (.pow (.var "x") (.int (-1))))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arctan (.pow (.var "x") (.int (-1)))))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))]
  priority := 205556
  description := "Rubi 4.17.3.0 4.7.5 #2, without the points where the substitution has no value"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#2"

/-- The heads `rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #3, without the points where the substitution has no value -/
def rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:3"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))]
  priority := 205557
  description := "Rubi 4.17.3.0 4.7.5 #3, without the points where the substitution has no value"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#3"

/-- The heads `rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #4, without the points where the substitution has no value -/
def rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:4"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))]
  priority := 205558
  description := "Rubi 4.17.3.0 4.7.5 #4, without the points where the substitution has no value"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#4"

/-- The heads `rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #5, without the zeros of the square root -/
def rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:5"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arccos (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app1 .arccos (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "m"),
    .int (.var "n"),
    .ne (.var "d") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  priority := 205559
  description := "Rubi 4.17.3.0 4.7.5 #5, without the zeros of the square root"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#5"

/-- The heads `rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #5, off the branch cut of the square root -/
def rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:5"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arccos (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app1 .arccos (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "m"),
    .int (.var "n"),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))))]
  priority := 205559
  description := "Rubi 4.17.3.0 4.7.5 #5, off the branch cut of the square root"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#5"

/-- The heads `rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #6, without the zeros of the square root -/
def rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app1 .arcsin (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arcsin (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  priority := 205560
  description := "Rubi 4.17.3.0 4.7.5 #6, without the zeros of the square root"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#6"

/-- The heads `rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #6, off the branch cut of the square root -/
def rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app1 .arcsin (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arcsin (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))))]
  priority := 205560
  description := "Rubi 4.17.3.0 4.7.5 #6, off the branch cut of the square root"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#6"

/-- The heads `rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #7, without the points where the substitution has no value -/
def rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:7"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "m")) (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "d") (.int 0)]
  excluded := [(.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  offCutComplex := [(.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2))]
  priority := 205561
  description := "Rubi 4.17.3.0 4.7.5 #7, without the points where the substitution has no value"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#7"

/-- The heads `rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #8, without the points where the substitution has no value -/
def rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:8"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "m")) (.app1 .arctan (.pow (.var "x") (.int (-1))))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app1 .arctan (.pow (.var "x") (.int (-1)))))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .cot (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .mul (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  offCutComplex := [(.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2))]
  priority := 205562
  description := "Rubi 4.17.3.0 4.7.5 #8, without the points where the substitution has no value"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#8"

/-- The heads `rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #9, without the points where the substitution has no value -/
def rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))]
  priority := 205563
  description := "Rubi 4.17.3.0 4.7.5 #9, without the points where the substitution has no value"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#9"

/-- The heads `rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #10, without the zeros of the square root -/
def rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arcsin (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arcsin (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  priority := 205564
  description := "Rubi 4.17.3.0 4.7.5 #10, without the zeros of the square root"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#10"

/-- The heads `rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #10, off the branch cut of the square root -/
def rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arcsin (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arcsin (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))))]
  priority := 205564
  description := "Rubi 4.17.3.0 4.7.5 #10, off the branch cut of the square root"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#10"

/-- The heads `rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #11, without the points where the substitution has no value -/
def rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero : CalculusRule where
  id := "integration.rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:11"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "m")) (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "d") (.int 0)]
  excluded := [(.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  offCutComplex := [(.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2))]
  priority := 205565
  description := "Rubi 4.17.3.0 4.7.5 #11, without the points where the substitution has no value"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#11"

/-- The heads `rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads : List HeadSemantics := []

end OSR.Rubi
