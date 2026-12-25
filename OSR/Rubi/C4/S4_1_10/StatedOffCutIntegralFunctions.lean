module

public import OSR.HeadSemantics
public import OSR.Heads.CosIntegral
public import OSR.Heads.CoshIntegral
public import OSR.Heads.ImaginaryUnit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.10: CosIntegral and CoshIntegral, off the branch cut -/

namespace OSR.Rubi.S4_1_10

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.10 #7, off the branch cut of the special function -/
def rule7_offCut : CRule where
  id := "integration.rubi_4_1_10_r7_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "f") (.var "x")))])) (.pow (.var "d") (.int (-1))))
  independent := ["e", "f", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "f") (.var "x")))]
  priority := 204510
  description := "RUBI 4.1.10 #7, off the branch cut of the special function"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:7" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#7"

/-- The heads `rule7_offCut` uses, with their registered meanings. -/
noncomputable def rule7_offCut.heads : List OSR.HeadSem := [OSR.Heads.cosIntegral]

/-- RUBI 4.1.10 #6, off the branch cut of the special function -/
def rule6_offCut : CRule where
  id := "integration.rubi_4_1_10_r6_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.int 0) (.app2 .mul (.var "fz") (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "fz")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x")))])) (.pow (.var "d") (.int (-1))))
  independent := ["e", "f", "fz", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args [])))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "fz") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "fz")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x")))]
  priority := 204509
  description := "RUBI 4.1.10 #6, off the branch cut of the special function"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:6" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#6"

/-- The heads `rule6_offCut` uses, with their registered meanings. -/
noncomputable def rule6_offCut.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.coshIntegral]

/-- RUBI 4.1.10 #5, off the branch cut of the special function -/
def rule5_offCut : CRule where
  id := "integration.rubi_4_1_10_r5_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.int 0) (.app2 .mul (.var "fz") (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.var "fz")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "fz")) (.var "x")))])) (.pow (.var "d") (.int (-1))))
  independent := ["e", "f", "fz", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args [])))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "fz") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.var "fz")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "fz")) (.var "x")))]
  priority := 204508
  description := "RUBI 4.1.10 #5, off the branch cut of the special function"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:5" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#5"

/-- The heads `rule5_offCut` uses, with their registered meanings. -/
noncomputable def rule5_offCut.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.coshIntegral]

end OSR.Rubi.S4_1_10
