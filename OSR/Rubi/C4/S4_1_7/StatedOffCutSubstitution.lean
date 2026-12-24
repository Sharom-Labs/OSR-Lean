module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.7: substitution rules for ℂ off the branch cuts of the new bases -/

namespace OSR.Rubi.S4_1_7

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.7 #37, off a branch cut -/
def rule17_offCut : CRule where
  id := "integration.rubi_4_1_7_r37_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:37"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204390
  description := "RUBI 4.1.7 #37, off a branch cut"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:37" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#37"

/-- The heads `rule17_offCut` uses, with their registered meanings. -/
noncomputable def rule17_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.1.7 #40, off a branch cut -/
def rule20_offCut : CRule where
  id := "integration.rubi_4_1_7_r40_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204393
  description := "RUBI 4.1.7 #40, off a branch cut"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:40" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#40"

/-- The heads `rule20_offCut` uses, with their registered meanings. -/
noncomputable def rule20_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.1.7 #41, off a branch cut -/
def rule21_offCut : CRule where
  id := "integration.rubi_4_1_7_r41_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:41"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "d") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "f") (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204394
  description := "RUBI 4.1.7 #41, off a branch cut"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:41" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#41"

/-- The heads `rule21_offCut` uses, with their registered meanings. -/
noncomputable def rule21_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.1.7 #44, off a branch cut -/
def rule24_offCut : CRule where
  id := "integration.rubi_4_1_7_r44_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:44"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204397
  description := "RUBI 4.1.7 #44, off a branch cut"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:44" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#44"

/-- The heads `rule24_offCut` uses, with their registered meanings. -/
noncomputable def rule24_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.1.7 #45, off a branch cut -/
def rule25_offCut : CRule where
  id := "integration.rubi_4_1_7_r45_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:45"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "d") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "f") (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204398
  description := "RUBI 4.1.7 #45, off a branch cut"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:45" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#45"

/-- The heads `rule25_offCut` uses, with their registered meanings. -/
noncomputable def rule25_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.1.7 #48, off a branch cut -/
def rule28_offCut : CRule where
  id := "integration.rubi_4_1_7_r48_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204401
  description := "RUBI 4.1.7 #48, off a branch cut"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:48" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#48"

/-- The heads `rule28_offCut` uses, with their registered meanings. -/
noncomputable def rule28_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.1.7 #49, off a branch cut -/
def rule29_offCut : CRule where
  id := "integration.rubi_4_1_7_r49_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:49"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)),
    (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204402
  description := "RUBI 4.1.7 #49, off a branch cut"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:49" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#49"

/-- The heads `rule29_offCut` uses, with their registered meanings. -/
noncomputable def rule29_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.1.7 #53, off a branch cut -/
def rule33_offCut : CRule where
  id := "integration.rubi_4_1_7_r53_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:53"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "d", "n", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204406
  description := "RUBI 4.1.7 #53, off a branch cut"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:53" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#53"

/-- The heads `rule33_offCut` uses, with their registered meanings. -/
noncomputable def rule33_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.1.7 #54, off a branch cut -/
def rule34_offCut : CRule where
  id := "integration.rubi_4_1_7_r54_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:54"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "c") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1)))) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "f") (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["c", "e", "f", "m", "d", "n", "a", "b", "p"]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204407
  description := "RUBI 4.1.7 #54, off a branch cut"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:54" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#54"

/-- The heads `rule34_offCut` uses, with their registered meanings. -/
noncomputable def rule34_offCut.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_1_7
