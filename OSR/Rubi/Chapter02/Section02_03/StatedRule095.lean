module

public import OSR.HeadSemantics
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 2.3: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Release 2.3 #95, without a sign condition on a. -/
def rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients : CalculusRule where
  id := "integration.rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:95"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.var "n")) (.app1 .ln (.var "F"))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "n"]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))))]
  priority := 2776
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#95", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients.heads : List HeadSemantics := []

end OSR.Rubi
