module

public import OSR.Toolkit.ImaginaryLogarithmFactor
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.7: the exponential form of a power of a sine, cosine, secant, or cosecant, off a branch cut -/

namespace OSR.Rubi.S4_7_7

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.7 #9, off the branch cut of the new base -/
def rule9_offCut : CRule where
  id := "integration.rubi_4_7_7_r9_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n"))) (.pow (.pow (.app2 .add (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.int (-1)))))]
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  priority := 205684
  description := "RUBI 4.7.7 #9, off the branch cut of the new base"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:9" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#9"

/-- The heads `rule9_offCut` uses, with their registered meanings. -/
noncomputable def rule9_offCut.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.7 #10, off the branch cut of the new base -/
def rule10_offCut : CRule where
  id := "integration.rubi_4_7_7_r10_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.int (-1)))))]
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  priority := 205685
  description := "RUBI 4.7.7 #10, off the branch cut of the new base"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:10" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#10"

/-- The heads `rule10_offCut` uses, with their registered meanings. -/
noncomputable def rule10_offCut.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.7 #23, off the branch cut of the new base -/
def rule25_offCut : CRule where
  id := "integration.rubi_4_7_7_r23_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n"))) (.pow (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.pow (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))))]
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  priority := 205698
  description := "RUBI 4.7.7 #23, off the branch cut of the new base"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:23" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#23"

/-- The heads `rule25_offCut` uses, with their registered meanings. -/
noncomputable def rule25_offCut.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.7 #24, off the branch cut of the new base -/
def rule26_offCut : CRule where
  id := "integration.rubi_4_7_7_r24_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.var "n")) (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n"))) (.pow (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.var "n")) (.int (-1)))))]
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))))]
  priority := 205699
  description := "RUBI 4.7.7 #24, off the branch cut of the new base"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:24" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#24"

/-- The heads `rule26_offCut` uses, with their registered meanings. -/
noncomputable def rule26_offCut.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

end OSR.Rubi.S4_7_7
