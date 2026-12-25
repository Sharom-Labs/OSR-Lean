module

public import OSR.Heads.PolyLog
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.2.3 #17 -/
def rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction : CalculusRule where
  id := "integration.rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))]))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.var "r")) (.var "s")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))])) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["h", "a", "b", "c", "d", "g", "e", "f", "p", "q", "r", "s"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "s"),
    .gt (.var "s") (.int 0),
    .eq (.app2 .add (.var "p") (.var "q")) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))), (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))]
  priority := 203605
  description := "RUBI 3.2.3 #17"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:17" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#17"

/-- The heads `rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 3.2.3 #18 -/
def rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction : CalculusRule where
  id := "integration.rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))) (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .mul (.var "j") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "t"))) (.var "u"))))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .mul (.var "j") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "t"))) (.var "u"))))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.app2 .add (.var "s") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.var "h")) (.var "t")) (.var "u")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.app2 .add (.var "s") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.int 1))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1)))))]
  independent := ["k", "a", "b", "c", "d", "i", "j", "g", "h", "t", "u", "e", "f", "p", "q", "r", "s"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.var "p") (.var "q")) (.int 0),
    .ne (.var "s") (.int (-1)),
    .ne (.var "k") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "t") (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "s") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))), (.app2 .mul (.var "i") (.pow (.app2 .mul (.var "j") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "t"))) (.var "u")))]
  priority := 203606
  description := "RUBI 3.2.3 #18"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:18" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#18"

/-- The heads `rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads : List HeadSemantics := []

/-- RUBI 3.2.3 #19 -/
def rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction : CalculusRule where
  id := "integration.rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.var "p")) (.var "r")) (.var "s")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))])) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["h", "a", "b", "c", "d", "n", "g", "e", "f", "p", "q", "r", "s"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "s"),
    .gt (.var "s") (.int 0),
    .eq (.app2 .add (.var "p") (.var "q")) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))]
  priority := 203607
  description := "RUBI 3.2.3 #19"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:19" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#19"

/-- The heads `rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 3.2.3 #13 -/
def rubi03_02_03Rule017PolynomialTimesLogOfPowerOfTwoLinearPowersOverPolynomialExpansion : CalculusRule where
  id := "integration.rubi03_02_03Rule017PolynomialTimesLogOfPowerOfTwoLinearPowersOverPolynomialExpansion"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.var "I1")) (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "I2"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))),
    ("I2", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
    ("I3", (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["e", "f", "a", "b", "p", "c", "d", "q", "r"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))), (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))]
  priority := 203610
  description := "RUBI 3.2.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:13" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#13"

/-- The heads `rubi03_02_03Rule017PolynomialTimesLogOfPowerOfTwoLinearPowersOverPolynomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule017PolynomialTimesLogOfPowerOfTwoLinearPowersOverPolynomialExpansion.heads : List HeadSemantics := []

/-- RUBI 3.2.3 #20 -/
def rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")) (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["e", "f", "a", "b", "p", "c", "d", "q", "r", "s"]
  conditions := [.int (.var "s"),
    .gt (.var "s") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 203611
  description := "RUBI 3.2.3 #20"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:20" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#20"

/-- The heads `rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 3.2.3 #14 -/
def rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated : CalculusRule where
  id := "integration.rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))))]
  independent := ["e", "f", "a", "b", "p", "c", "d", "q", "r", "s"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "s") (.int 0)]
  priority := 203612
  description := "RUBI 3.2.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:14" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#14"

/-- The heads `rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 3.2.3 #16 -/
def rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting : CalculusRule where
  id := "integration.rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "g") (.app2 .mul (.fn "v" (.args [(.var "x")])) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.int (-1)))))) (.var "r")))) (.var "s")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "g") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.int (-1)))) (.var "r")))) (.var "s"))))]
  independent := ["e", "f", "g", "w0", "w1", "r", "s"]
  conditions := [.ne (.var "w1") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "s") (.int 0)]
  priority := 203614
  description := "RUBI 3.2.3 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:16" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#16"

/-- The heads `rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
