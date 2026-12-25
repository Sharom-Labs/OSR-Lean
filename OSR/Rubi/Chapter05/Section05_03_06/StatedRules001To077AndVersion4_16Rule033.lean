module

public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.3.6 Exponentials of inverse tangent: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.3.6 #1 -/
def rubi05_03_06Rule001ExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule001ExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["n", "a"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206366
  description := "RUBI 5.3.6 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:1" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#1"

/-- The heads `rubi05_03_06Rule001ExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule001ExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #2 -/
def rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["m", "n", "a"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206367
  description := "RUBI 5.3.6 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:2" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#2"

/-- The heads `rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #3 -/
def rubi05_03_06Rule003ExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule003ExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:3"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["n", "a"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206368
  description := "RUBI 5.3.6 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:3" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#3"

/-- The heads `rubi05_03_06Rule003ExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule003ExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #4 -/
def rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["m", "n", "a"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206369
  description := "RUBI 5.3.6 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:4" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#4"

/-- The heads `rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #5 -/
def rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206370
  description := "RUBI 5.3.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#5"

/-- The heads `rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #6 -/
def rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206371
  description := "RUBI 5.3.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:6" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#6"

/-- The heads `rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #8 -/
def rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.pow (.int (-1)) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.var "c") (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .gt (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 206373
  description := "RUBI 5.3.6 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:8" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#8"

/-- The heads `rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #9 -/
def rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))]
  priority := 206374
  description := "RUBI 5.3.6 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:9" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#9"

/-- The heads `rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #11 -/
def rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.var "a") (.var "x"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  independent := ["n", "a", "c", "d"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206376
  description := "RUBI 5.3.6 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:11" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#11"

/-- The heads `rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #12 -/
def rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction : CalculusRule where
  id := "integration.rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .mul (.var "c") (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206377
  description := "RUBI 5.3.6 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:12" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#12"

/-- The heads `rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #14 -/
def rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206379
  description := "RUBI 5.3.6 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:14" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#14"

/-- The heads `rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #15 -/
def rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206380
  description := "RUBI 5.3.6 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:15" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#15"

/-- The heads `rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #16 -/
def rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "c") (.int 0)]
  priority := 206381
  description := "RUBI 5.3.6 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:16" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#16"

/-- The heads `rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #17 -/
def rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n"))) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "c") (.int 0)]
  priority := 206382
  description := "RUBI 5.3.6 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:17" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#17"

/-- The heads `rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #18 -/
def rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))]
  priority := 206383
  description := "RUBI 5.3.6 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:18" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#18"

/-- The heads `rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #19 -/
def rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "n")) (.var "x")))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  independent := ["n", "a", "c", "d"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206384
  description := "RUBI 5.3.6 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:19" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#19"

/-- The heads `rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #20 -/
def rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction : CalculusRule where
  id := "integration.rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.var "p") (.int (-1)),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206385
  description := "RUBI 5.3.6 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:20" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#20"

/-- The heads `rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #21 -/
def rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm : CalculusRule where
  id := "integration.rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "n")) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.int (-1))))
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .eq (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1)))) (.int 0),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206386
  description := "RUBI 5.3.6 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:21" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#21"

/-- The heads `rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #22 -/
def rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction : CalculusRule where
  id := "integration.rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1))) (.var "a")) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206387
  description := "RUBI 5.3.6 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:22" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#22"

/-- The heads `rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #23 -/
def rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206388
  description := "RUBI 5.3.6 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:23" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#23"

/-- The heads `rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #24 -/
def rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206389
  description := "RUBI 5.3.6 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:24" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#24"

/-- The heads `rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #25 -/
def rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "c") (.int 0)]
  priority := 206390
  description := "RUBI 5.3.6 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:25" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#25"

/-- The heads `rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #26 -/
def rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n"))) (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "c") (.int 0)]
  priority := 206391
  description := "RUBI 5.3.6 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:26" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#26"

/-- The heads `rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #27 -/
def rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))]
  priority := 206392
  description := "RUBI 5.3.6 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:27" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#27"

/-- The heads `rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #28 -/
def rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206393
  description := "RUBI 5.3.6 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:28" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#28"

/-- The heads `rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #29 -/
def rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206394
  description := "RUBI 5.3.6 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:29" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#29"

/-- The heads `rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #30 -/
def rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))]
  priority := 206395
  description := "RUBI 5.3.6 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:30" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#30"

/-- The heads `rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #32 -/
def rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206397
  description := "RUBI 5.3.6 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:32" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#32"

/-- The heads `rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- Rubi 4.17.3.0 5.3.6 #35 -/
def rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))) (.var "p")))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")))) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206398
  description := "Rubi 4.17.3.0 5.3.6 #35"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#35"

/-- The heads `rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #34 -/
def rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))]
  priority := 206399
  description := "RUBI 5.3.6 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:34" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#34"

/-- The heads `rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #35 -/
def rubi05_03_06Rule037ExpOfArctanOfLinearRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule037ExpOfArctanOfLinearRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:35"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["n", "c", "a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))]
  priority := 206400
  description := "RUBI 5.3.6 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:35" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#35"

/-- The heads `rubi05_03_06Rule037ExpOfArctanOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule037ExpOfArctanOfLinearRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #36 -/
def rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.head ⟨"nums1", "i"⟩ (.args [])) (.var "m")) (.var "n")) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "c")))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["m", "n", "c", "a", "b"]
  conditions := [.int (.var "m"),
    .ge (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int (-2)),
    .ge (.int 2) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))]
  priority := 206401
  description := "RUBI 5.3.6 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:36" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#36"

/-- The heads `rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #37 -/
def rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["d", "e", "m", "n", "c", "a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))]
  priority := 206402
  description := "RUBI 5.3.6 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:37" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#37"

/-- The heads `rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #38 -/
def rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int (-1)))) (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.int 1) (.pow (.var "a") (.int 2))))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))]
  priority := 206403
  description := "RUBI 5.3.6 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:38" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#38"

/-- The heads `rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #41 -/
def rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.pow (.int (-1)) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["n", "a"]
  conditions := [.int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206406
  description := "RUBI 5.3.6 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:41" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#41"

/-- The heads `rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #42 -/
def rubi05_03_06Rule044ExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule044ExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:42"
  shape := .antiderivSubst; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["n", "a"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206407
  description := "RUBI 5.3.6 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:42" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#42"

/-- The heads `rubi05_03_06Rule044ExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule044ExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #43 -/
def rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:43"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "n", "a"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206408
  description := "RUBI 5.3.6 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:43" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#43"

/-- The heads `rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #44 -/
def rubi05_03_06Rule046ExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule046ExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:44"
  shape := .antiderivSubst; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["n", "a"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206409
  description := "RUBI 5.3.6 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:44" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#44"

/-- The heads `rubi05_03_06Rule046ExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule046ExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #45 -/
def rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:45"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "n", "a"]
  conditions := [.nint (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")),
    .int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 206410
  description := "RUBI 5.3.6 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:45" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#45"

/-- The heads `rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #46 -/
def rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:46"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "n", "a"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206411
  description := "RUBI 5.3.6 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:46" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#46"

/-- The heads `rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #47 -/
def rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:47"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "n", "a"]
  conditions := [.nint (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .nint (.var "m"),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 206412
  description := "RUBI 5.3.6 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:47" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#47"

/-- The heads `rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #48 -/
def rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.var "p"),
    .ne (.var "d") (.int 0)]
  priority := 206413
  description := "RUBI 5.3.6 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:48" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#48"

/-- The heads `rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #49 -/
def rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.ne (.var "d") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))]
  priority := 206414
  description := "RUBI 5.3.6 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:49" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#49"

/-- The heads `rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #50 -/
def rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:50"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206415
  description := "RUBI 5.3.6 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:50" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#50"

/-- The heads `rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #51 -/
def rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:51"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206416
  description := "RUBI 5.3.6 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:51" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#51"

/-- The heads `rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #52 -/
def rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.or (.int (.var "p")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  priority := 206417
  description := "RUBI 5.3.6 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:52" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#52"

/-- The heads `rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #53 -/
def rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:53"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206418
  description := "RUBI 5.3.6 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:53" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#53"

/-- The heads `rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #54 -/
def rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.or (.int (.var "p")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  priority := 206419
  description := "RUBI 5.3.6 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:54" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#54"

/-- The heads `rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #56 -/
def rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:56"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x")))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  independent := ["n", "a", "c", "d"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206421
  description := "RUBI 5.3.6 #56"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:56" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#56"

/-- The heads `rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #57 -/
def rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction : CalculusRule where
  id := "integration.rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .mul (.var "c") (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206422
  description := "RUBI 5.3.6 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:57" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#57"

/-- The heads `rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #58 -/
def rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:58"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.var "x")))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  independent := ["n", "a", "c", "d"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206423
  description := "RUBI 5.3.6 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:58" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#58"

/-- The heads `rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #59 -/
def rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction : CalculusRule where
  id := "integration.rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "n")) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206424
  description := "RUBI 5.3.6 #59"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:59" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#59"

/-- The heads `rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #61 -/
def rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction : CalculusRule where
  id := "integration.rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.var "a")) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 3)) (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 4) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206426
  description := "RUBI 5.3.6 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:61" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#61"

/-- The heads `rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #63 -/
def rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .int (.var "p")]
  priority := 206428
  description := "RUBI 5.3.6 #63"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:63" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#63"

/-- The heads `rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #64 -/
def rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c"))]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  priority := 206429
  description := "RUBI 5.3.6 #64"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:64" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#64"

/-- The heads `rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #65 -/
def rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "p")) (.pow (.pow (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .int (.app2 .mul (.int 2) (.var "p")),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206430
  description := "RUBI 5.3.6 #65"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:65" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#65"

/-- The heads `rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #66 -/
def rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:66"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206431
  description := "RUBI 5.3.6 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:66" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#66"

/-- The heads `rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #67 -/
def rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:67"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206432
  description := "RUBI 5.3.6 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:67" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#67"

/-- The heads `rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #68 -/
def rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:68"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206433
  description := "RUBI 5.3.6 #68"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:68" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#68"

/-- The heads `rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #69 -/
def rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  priority := 206434
  description := "RUBI 5.3.6 #69"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:69" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#69"

/-- The heads `rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #70 -/
def rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  result := (.app2 .mul (.pow (.int (-1)) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.app1 .arctan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))))]
  independent := ["n", "c", "a", "b"]
  conditions := [.int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .or (.ne (.var "b") (.int 0)) (.defined (.app1 .arctan (.app2 .mul (.var "c") (.var "a"))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))]
  priority := 206435
  description := "RUBI 5.3.6 #70"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:70" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#70"

/-- The heads `rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #71 -/
def rubi05_03_06Rule073ExpOfArccotOfLinearRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule073ExpOfArccotOfLinearRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:71"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["n", "c", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))) (.int 2)))]
  priority := 206436
  description := "RUBI 5.3.6 #71"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:71" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#71"

/-- The heads `rubi05_03_06Rule073ExpOfArccotOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule073ExpOfArccotOfLinearRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #72 -/
def rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:72"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.head ⟨"nums1", "i"⟩ (.args [])) (.var "m")) (.var "n")) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int (-1)) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["m", "n", "c", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int (-1)),
    .gt (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206437
  description := "RUBI 5.3.6 #72"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:72" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#72"

/-- The heads `rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitution.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #73 -/
def rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:73"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["d", "e", "m", "n", "c", "a", "b"]
  conditions := [.nint (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206438
  description := "RUBI 5.3.6 #73"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:73" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#73"

/-- The heads `rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #74 -/
def rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:74"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int (-1)))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.int 1) (.pow (.var "a") (.int 2))))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .add (.int (-1)) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))) (.int 2)))]
  priority := 206439
  description := "RUBI 5.3.6 #74"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:74" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#74"

/-- The heads `rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #75 -/
def rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting : CalculusRule where
  id := "integration.rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.nint (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.int 1) (.pow (.var "a") (.int 2))))) (.int 0),
    .nint (.var "p"),
    .ge (.int 0) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int (-1)))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206440
  description := "RUBI 5.3.6 #75"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:75" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#75"

/-- The heads `rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.6 #33 -/
def rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 206442
  description := "RUBI 5.3.6 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:33" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#33"

/-- The heads `rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

end

end OSR.Rubi
