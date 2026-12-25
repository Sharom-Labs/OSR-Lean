module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.7: a sum of a sine and a cosine as one sine -/

namespace OSR.Rubi.S4_1_7

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.7 #33, where the square root of c^2 + d^2 is not 0 -/
def rule75_nonzero_radius : CRule where
  id := "integration.rubi_4_1_7_r33_nonzero_radius"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:33"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 2)) (.app1 .sin (.app2 .add (.app2 .add (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "c"), (.var "d")])) (.var "e")) (.app2 .mul (.var "f") (.var "x"))))) (.int 2)))) (.var "p")))]
  independent := ["a", "b", "c", "e", "f", "d", "p"]
  conditions := [.ne (.app2 .root (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 2)) (.int 0)]
  priority := 204445
  description := "RUBI 4.1.7 #33, where the square root of c^2 + d^2 is not 0"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:33" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#33"

/-- The heads `rule75_nonzero_radius` uses, with their registered meanings. -/
noncomputable def rule75_nonzero_radius.heads : List OSR.HeadSem := [OSR.Heads.atan2]

end OSR.Rubi.S4_1_7
