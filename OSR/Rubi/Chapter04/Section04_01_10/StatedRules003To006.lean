module

public import OSR.Heads.CoshIntegral
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.SinhIntegral
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.10 (c+d x)^m (a+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.10 #3 -/
def rubi04_01_10Rule003SinOverLinearClosedForm : CalculusRule where
  id := "integration.rubi04_01_10Rule003SinOverLinearClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.int 0) (.app2 .mul (.var "fz") (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "fz")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x")))]))) (.pow (.var "d") (.int (-1))))
  independent := ["e", "f", "fz", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args [])))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204506
  description := "RUBI 4.1.10 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:3" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#3"

/-- The heads `rubi04_01_10Rule003SinOverLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_10Rule003SinOverLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.sinhIntegral]

/-- RUBI 4.1.10 #5 -/
def rubi04_01_10Rule005SinOverLinearClosedForm : CalculusRule where
  id := "integration.rubi04_01_10Rule005SinOverLinearClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.int 0) (.app2 .mul (.var "fz") (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.var "fz")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "fz")) (.var "x")))])) (.pow (.var "d") (.int (-1))))
  independent := ["e", "f", "fz", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args [])))) (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "fz")) (.pow (.var "d") (.int (-1)))),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204508
  description := "RUBI 4.1.10 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:5" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#5"

/-- The heads `rubi04_01_10Rule005SinOverLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_10Rule005SinOverLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.coshIntegral]

/-- RUBI 4.1.10 #6 -/
def rubi04_01_10Rule006SinOverLinearClosedForm : CalculusRule where
  id := "integration.rubi04_01_10Rule006SinOverLinearClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.int 0) (.app2 .mul (.var "fz") (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "fz")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x")))])) (.pow (.var "d") (.int (-1))))
  independent := ["e", "f", "fz", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args [])))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204509
  description := "RUBI 4.1.10 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:6" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#6"

/-- The heads `rubi04_01_10Rule006SinOverLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_10Rule006SinOverLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.coshIntegral]

end

end OSR.Rubi
