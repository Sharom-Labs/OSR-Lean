module

public import OSR.Heads.CosIntegral
public import OSR.Heads.SinIntegral
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.10 (c+d x)^m (a+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.10 #4 -/
def rubi04_01_10Rule004SinOverLinearClosedForm : CalculusRule where
  id := "integration.rubi04_01_10Rule004SinOverLinearClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))])) (.pow (.var "d") (.int (-1))))
  independent := ["e", "f", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204507
  description := "RUBI 4.1.10 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:4" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#4"

/-- The heads `rubi04_01_10Rule004SinOverLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_10Rule004SinOverLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 4.1.10 #7 -/
def rubi04_01_10Rule007SinOverLinearClosedForm : CalculusRule where
  id := "integration.rubi04_01_10Rule007SinOverLinearClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "f") (.var "x")))])) (.pow (.var "d") (.int (-1))))
  independent := ["e", "f", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204510
  description := "RUBI 4.1.10 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:7" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#7"

/-- The heads `rubi04_01_10Rule007SinOverLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_10Rule007SinOverLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

end

end OSR.Rubi
