module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.3.7 Miscellaneous inverse tangent: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.3.7 #71 -/
def rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion : CalculusRule where
  id := "integration.rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .arctan (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.app1 .ln (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app1 .ln (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app1 .ln (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["v0", "v1", "w0", "w1", "a", "b"]
  conditions := [.ne (.var "v1") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))]
  priority := 206517
  description := "RUBI 5.3.7 #71"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:71" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#71"

/-- The heads `rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

end

end OSR.Rubi
