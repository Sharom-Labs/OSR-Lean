module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.3.6 Exponentials of inverse tangent: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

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

end

end OSR.Rubi
