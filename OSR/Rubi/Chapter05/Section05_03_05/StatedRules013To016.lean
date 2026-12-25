module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.3.5 u (a+b arctan(c+d x))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.3.5 #13 -/
def rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.or (.ne (.var "b") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 206358
  description := "RUBI 5.3.5 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#13"

/-- The heads `rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.5 #14 -/
def rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.or (.ne (.var "b") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "a") (.int (-2)))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  priority := 206359
  description := "RUBI 5.3.5 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:14" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#14"

/-- The heads `rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.5 #15 -/
def rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated : CalculusRule where
  id := "integration.rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.nrat (.var "n")]
  priority := 206360
  description := "RUBI 5.3.5 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:15" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#15"

/-- The heads `rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 5.3.5 #16 -/
def rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated : CalculusRule where
  id := "integration.rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.nrat (.var "n")]
  priority := 206361
  description := "RUBI 5.3.5 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:16" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#16"

/-- The heads `rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
