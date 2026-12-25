module

public import OSR.HeadSemantics
public import OSR.Heads.Atan2
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.6: one cosine with a phase, off the branch cut -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.6 #8, off the branch cut of the new base -/
def rule8_offCut : CRule where
  id := "integration.rubi_4_1_6_r8_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1)))) (.app1 .cos (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "b"), (.var "c")]))))))) (.int 2)))]
  independent := ["a", "b", "d", "e", "c"]
  conditions := [.defined (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "b"), (.var "c")])),
    .ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1))))]
  priority := 204324
  description := "RUBI 4.1.6 #8, off the branch cut of the new base"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:8" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#8"

/-- The heads `rule8_offCut` uses, with their registered meanings. -/
noncomputable def rule8_offCut.heads : List OSR.HeadSem := [OSR.Heads.atan2]

/-- RUBI 4.1.6 #12, off the branch cut of the new base -/
def rule18_offCut : CRule where
  id := "integration.rubi_4_1_6_r12_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1)))) (.app1 .cos (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "b"), (.var "c")]))))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "c"]
  conditions := [.defined (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "b"), (.var "c")])),
    .ne (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1))))]
  priority := 204332
  description := "RUBI 4.1.6 #12, off the branch cut of the new base"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:12" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#12"

/-- The heads `rule18_offCut` uses, with their registered meanings. -/
noncomputable def rule18_offCut.heads : List OSR.HeadSem := [OSR.Heads.atan2]

end OSR.Rubi.S4_1_6
