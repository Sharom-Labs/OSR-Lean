module

public import OSR.Heads.Comparison
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.PolyLog
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.3.4 u (a+b arctan(c x))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.3.4 #13 -/
def rubi05_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanClosedForm : CalculusRule where
  id := "integration.rubi05_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206189
  description := "RUBI 5.3.4 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#13"

/-- The heads `rubi05_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #14 -/
def rubi05_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccotClosedForm : CalculusRule where
  id := "integration.rubi05_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccotClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206190
  description := "RUBI 5.3.4 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:14" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#14"

/-- The heads `rubi05_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccotClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccotClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #111 -/
def rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:111"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .arctanh (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  priority := 206293
  description := "RUBI 5.3.4 #111"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:111" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#111"

/-- The heads `rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #112 -/
def rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:112"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  priority := 206294
  description := "RUBI 5.3.4 #112"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:112" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#112"

/-- The heads `rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #113 -/
def rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:113"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .arctanh (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  priority := 206295
  description := "RUBI 5.3.4 #113"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:113" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#113"

/-- The heads `rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #114 -/
def rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:114"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  priority := 206296
  description := "RUBI 5.3.4 #114"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:114" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#114"

/-- The heads `rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #117 -/
def rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:117"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2))), (.fn "u" (.args [(.var "x")]))]
  priority := 206299
  description := "RUBI 5.3.4 #117"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:117" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#117"

/-- The heads `rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 5.3.4 #118 -/
def rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:118"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2))), (.fn "u" (.args [(.var "x")]))]
  priority := 206300
  description := "RUBI 5.3.4 #118"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:118" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#118"

/-- The heads `rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 5.3.4 #119 -/
def rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:119"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2))), (.fn "u" (.args [(.var "x")]))]
  priority := 206301
  description := "RUBI 5.3.4 #119"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:119" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#119"

/-- The heads `rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 5.3.4 #120 -/
def rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:120"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2))), (.fn "u" (.args [(.var "x")]))]
  priority := 206302
  description := "RUBI 5.3.4 #120"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:120" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#120"

/-- The heads `rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 5.3.4 #121 -/
def rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:121"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "k", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206303
  description := "RUBI 5.3.4 #121"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:121" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#121"

/-- The heads `rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 5.3.4 #122 -/
def rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:122"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "k", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206304
  description := "RUBI 5.3.4 #122"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:122" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#122"

/-- The heads `rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 5.3.4 #123 -/
def rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:123"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "k", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206305
  description := "RUBI 5.3.4 #123"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:123" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#123"

/-- The heads `rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 5.3.4 #124 -/
def rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:124"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "k", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206306
  description := "RUBI 5.3.4 #124"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:124" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#124"

/-- The heads `rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

end

end OSR.Rubi
