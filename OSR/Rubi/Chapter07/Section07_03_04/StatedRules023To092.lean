module

public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.PolyLog
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.4 u (a+b arctanh(c x))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.3.1 #37 -/
def rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:37"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207366
  description := "RUBI 7.3.1 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:37" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#37"

/-- The heads `rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog]

/-- RUBI 7.3.1 #38 -/
def rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:38"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207367
  description := "RUBI 7.3.1 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:38" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#38"

/-- The heads `rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog]

/-- RUBI 7.3.1 #103 -/
def rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:103"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .root (.var "d") (.int 2)) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.app1 .arctanh (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .root (.var "d") (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .root (.var "d") (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))]))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutReal := [(.app2 .mul (.var "c") (.var "x"))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))]
  priority := 207434
  description := "RUBI 7.3.1 #103"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:103" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#103"

/-- The heads `rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 7.3.1 #104 -/
def rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:104"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .root (.var "d") (.int 2)) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .arctanh (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .root (.var "d") (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .root (.var "d") (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))]))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207435
  description := "RUBI 7.3.1 #104"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:104" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#104"

/-- The heads `rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog]

end

end OSR.Rubi
