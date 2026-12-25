module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.3.9: corrected substitution rules -/

namespace OSR.Rubi.S4_3_9

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.9 #28, with cot -/
def rule10_corrected : CRule where
  id := "integration.rubi_4_3_9_r28_corrected"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 204907
  description := "RUBI 4.3.9 #28, with cot"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:28" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#28"

/-- The heads `rule10_corrected` uses, with their registered meanings. -/
noncomputable def rule10_corrected.heads : List OSR.HeadSem := []

/-- RUBI 4.3.9 #29, with g x -/
def rule13_corrected : CRule where
  id := "integration.rubi_4_3_9_r29_corrected"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 204910
  description := "RUBI 4.3.9 #29, with g x"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:29" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#29"

/-- The heads `rule13_corrected` uses, with their registered meanings. -/
noncomputable def rule13_corrected.heads : List OSR.HeadSem := []

/-- RUBI 4.3.9 #30, with g x -/
def rule14_corrected : CRule where
  id := "integration.rubi_4_3_9_r30_corrected"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "g" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 204911
  description := "RUBI 4.3.9 #30, with g x"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:30" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#30"

/-- The heads `rule14_corrected` uses, with their registered meanings. -/
noncomputable def rule14_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_3_9
