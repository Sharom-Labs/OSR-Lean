module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.9 #107 -/
def rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:107"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .int (.var "m"),
    .int (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 200847
  description := "RUBI 1.1.2.9 #107"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:107" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m#107"

/-- The heads `rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.2.9 #150 -/
def rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:150"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.fn "f1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")]))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.var "m")))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.app2 .mul (.int (-1)) (.app2 .add (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")])) (.app2 .mul (.fn "f1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")])) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")]))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.var "m")))))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "c", "p"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .defined (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")])),
    .defined (.fn "f1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")]))]
  priority := 200896
  description := "RUBI 1.1.2.9 #150"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:150" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m#150"

/-- The heads `rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := []

end

end OSR.Rubi
