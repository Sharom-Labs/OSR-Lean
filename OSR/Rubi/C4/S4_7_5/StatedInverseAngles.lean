module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.5: substitutions that turn m (c + d x) into m arctan(y), m arcsin(y), or m arccos(y) -/

namespace OSR.Rubi.S4_7_5

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 4.7.5 #1, without the points where the substitution has no value -/
def rule1_nonzero_cosine : CRule where
  id := "integration.release4173_4_7_5_r1_nonzero_cosine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:1"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#1"

/-- The heads `rule1_nonzero_cosine` uses, with their registered meanings. -/
noncomputable def rule1_nonzero_cosine.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #2, without the points where the substitution has no value -/
def rule2_nonzero_sine_and_cosine : CRule where
  id := "integration.release4173_4_7_5_r2_nonzero_sine_and_cosine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:2"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#2"

/-- The heads `rule2_nonzero_sine_and_cosine` uses, with their registered meanings. -/
noncomputable def rule2_nonzero_sine_and_cosine.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #3, without the points where the substitution has no value -/
def rule3_nonzero_cosine : CRule where
  id := "integration.release4173_4_7_5_r3_nonzero_cosine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:3"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#3"

/-- The heads `rule3_nonzero_cosine` uses, with their registered meanings. -/
noncomputable def rule3_nonzero_cosine.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #4, without the points where the substitution has no value -/
def rule4_nonzero_cosine : CRule where
  id := "integration.release4173_4_7_5_r4_nonzero_cosine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:4"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#4"

/-- The heads `rule4_nonzero_cosine` uses, with their registered meanings. -/
noncomputable def rule4_nonzero_cosine.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #5, without the zeros of the square root -/
def rule5_nonzero_sine : CRule where
  id := "integration.release4173_4_7_5_r5_nonzero_sine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:5"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#5"

/-- The heads `rule5_nonzero_sine` uses, with their registered meanings. -/
noncomputable def rule5_nonzero_sine.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #5, off the branch cut of the square root -/
def rule5_offCut : CRule where
  id := "integration.release4173_4_7_5_r5_off_cut"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:5"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#5"

/-- The heads `rule5_offCut` uses, with their registered meanings. -/
noncomputable def rule5_offCut.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #6, without the zeros of the square root -/
def rule6_nonzero_cosine : CRule where
  id := "integration.release4173_4_7_5_r6_nonzero_cosine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:6"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#6"

/-- The heads `rule6_nonzero_cosine` uses, with their registered meanings. -/
noncomputable def rule6_nonzero_cosine.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #6, off the branch cut of the square root -/
def rule6_offCut : CRule where
  id := "integration.release4173_4_7_5_r6_off_cut"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:6"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#6"

/-- The heads `rule6_offCut` uses, with their registered meanings. -/
noncomputable def rule6_offCut.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #7, without the points where the substitution has no value -/
def rule7_nonzero_cosine : CRule where
  id := "integration.release4173_4_7_5_r7_nonzero_cosine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:7"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#7"

/-- The heads `rule7_nonzero_cosine` uses, with their registered meanings. -/
noncomputable def rule7_nonzero_cosine.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #8, without the points where the substitution has no value -/
def rule8_nonzero_sine_and_cosine : CRule where
  id := "integration.release4173_4_7_5_r8_nonzero_sine_and_cosine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:8"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#8"

/-- The heads `rule8_nonzero_sine_and_cosine` uses, with their registered meanings. -/
noncomputable def rule8_nonzero_sine_and_cosine.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #9, without the points where the substitution has no value -/
def rule9_nonzero_cosine : CRule where
  id := "integration.release4173_4_7_5_r9_nonzero_cosine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:9"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#9"

/-- The heads `rule9_nonzero_cosine` uses, with their registered meanings. -/
noncomputable def rule9_nonzero_cosine.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #10, without the zeros of the square root -/
def rule10_nonzero_cosine : CRule where
  id := "integration.release4173_4_7_5_r10_nonzero_cosine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:10"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#10"

/-- The heads `rule10_nonzero_cosine` uses, with their registered meanings. -/
noncomputable def rule10_nonzero_cosine.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #10, off the branch cut of the square root -/
def rule10_offCut : CRule where
  id := "integration.release4173_4_7_5_r10_off_cut"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:10"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#10"

/-- The heads `rule10_offCut` uses, with their registered meanings. -/
noncomputable def rule10_offCut.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #11, without the points where the substitution has no value -/
def rule11_nonzero_cosine : CRule where
  id := "integration.release4173_4_7_5_r11_nonzero_cosine"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:11"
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
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#11"

/-- The heads `rule11_nonzero_cosine` uses, with their registered meanings. -/
noncomputable def rule11_nonzero_cosine.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_7_5
