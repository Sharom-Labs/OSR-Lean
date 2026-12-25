module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: variants for ℝ

The logarithms in the results are taken of absolute values, so that they have a real value wherever the
integrand has one. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.2.3 #3 with the logarithm of an absolute value. -/
def rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReductionListCopyRealForm : CalculusRule where
  id := "integration.rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReductionListCopyRealForm"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.var "h") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.var "r")) (.pow (.var "h") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "q")) (.var "r")) (.pow (.var "h") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "q", "r"]
  conditions := [.ne (.var "h") (.int 0)]
  priority := 620
  description := "integration.rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReductionListCopy"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:3" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#3"

/-- The heads `rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReductionListCopyRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReductionListCopyRealForm.heads : List HeadSemantics := []

/-- RUBI 3.2.3 #6 with the logarithm of an absolute value. -/
def rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyRealForm : CalculusRule where
  id := "integration.rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyRealForm"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.int 2)) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.int 2))) (.pow (.var "h") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "p")) (.var "r")) (.pow (.var "h") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "q")) (.var "r")) (.pow (.var "h") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "q", "r"]
  conditions := [.ne (.var "h") (.int 0)]
  priority := 630
  description := "integration.rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:6" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#6"

/-- The heads `rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyRealForm.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0, 3.2.3 #3 with the logarithm of an absolute value. -/
def rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReductionRealForm : CalculusRule where
  id := "integration.rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReductionRealForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.var "h") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.var "r")) (.pow (.var "h") (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "q")) (.var "r")) (.pow (.var "h") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "h") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "q", "r"]
  priority := 3064
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReductionRealForm.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0, 3.2.3 #7 with the logarithm of an absolute value. -/
def rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReductionRealForm : CalculusRule where
  id := "integration.rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReductionRealForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.int (2))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.int (2)))) (.pow (.var "h") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "p")) (.var "r")) (.pow (.var "h") (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "q")) (.var "r")) (.pow (.var "h") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "h") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "q", "r"]
  priority := 3067
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReductionRealForm.heads : List HeadSemantics := []

/-- RUBI 3.2.3 #5 with `s ln|u|` for `ln (u ^ s)`. -/
def rubi03_02_03Rule005SquareOfLogOfPowerOfTwoLinearPowersOverLinearExpansionRealForm : CalculusRule where
  id := "integration.rubi03_02_03Rule005SquareOfLogOfPowerOfTwoLinearPowersOverLinearExpansionRealForm"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.int 2)) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .add (.app2 .add (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))) (.app2 .add (.app2 .mul (.int 2) (.var "I2")) (.var "I3"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int 2)) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "q", "r"]
  conditions := []
  priority := 3790
  description := "RUBI 3.2.3 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:5" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#5"

/-- The heads `rubi03_02_03Rule005SquareOfLogOfPowerOfTwoLinearPowersOverLinearExpansionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule005SquareOfLogOfPowerOfTwoLinearPowersOverLinearExpansionRealForm.heads : List HeadSemantics := []

/-- RUBI 3.2.3 #9 with `s ln|u|` for `ln (u ^ s)`. -/
def rubi03_02_03Rule010LinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearExpansionRealForm : CalculusRule where
  id := "integration.rubi03_02_03Rule010LinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearExpansionRealForm"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .add (.var "j") (.app2 .mul (.var "k") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))) (.var "I1")) (.var "I2")) (.var "I3"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.pow (.app2 .add (.var "j") (.app2 .mul (.var "k") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "j") (.app2 .mul (.var "k") (.var "x"))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "j") (.app2 .mul (.var "k") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "s", "t", "n", "p", "q", "r"]
  conditions := []
  priority := 11930
  description := "RUBI 3.2.3 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:9" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#9"

/-- The heads `rubi03_02_03Rule010LinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearExpansionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule010LinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearExpansionRealForm.heads : List HeadSemantics := []

/-- RUBI 3.2.3 #13 with the logarithm of an absolute value. -/
def rubi03_02_03Rule017PolynomialTimesLogOfPowerOfTwoLinearPowersOverPolynomialExpansionRealForm : CalculusRule where
  id := "integration.rubi03_02_03Rule017PolynomialTimesLogOfPowerOfTwoLinearPowersOverPolynomialExpansionRealForm"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.var "I1")) (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "I2"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.app1 .ln (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))),
    ("I3", (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["e", "f", "a", "b", "p", "c", "d", "q", "r"]
  conditions := []
  priority := 203610
  description := "RUBI 3.2.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:13" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#13"

/-- The heads `rubi03_02_03Rule017PolynomialTimesLogOfPowerOfTwoLinearPowersOverPolynomialExpansionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule017PolynomialTimesLogOfPowerOfTwoLinearPowersOverPolynomialExpansionRealForm.heads : List HeadSemantics := []

end

end OSR.Rubi
