module

public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.8 #75 -/
def rubi01_01_02_08Rule004XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule004XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "n") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))))))]
  independent := ["e", "m", "c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)]
  priority := 200703
  description := "RUBI 1.1.2.8 #75"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:75" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#75"

/-- The heads `rubi01_01_02_08Rule004XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule004XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.1.2.8 #76 -/
def rubi01_01_02_08Rule005XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule005XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:76"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")), (.app2 .mul (.var "e") (.var "x"))]) (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.var "e")) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.var "e")) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.var "e")) (.var "c")) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")), (.app2 .mul (.var "e") (.var "x"))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")), (.app2 .mul (.var "e") (.var "x"))]) (.args [(.var "x")]))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))))))]
  independent := ["e", "m", "c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int (-1)),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 200704
  description := "RUBI 1.1.2.8 #76"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:76" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#76"

/-- The heads `rubi01_01_02_08Rule005XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule005XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.1.2.8 #82 -/
def rubi01_01_02_08Rule011XPowerTimesLinearPowerOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule011XPowerTimesLinearPowerOverQuadraticBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:82"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.var "x")]) (.args [(.var "x")])) (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.var "x")]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.var "x")]) (.args [(.var "x")]))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "c", "d", "n", "a", "b"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 200710
  description := "RUBI 1.1.2.8 #82"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:82" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#82"

/-- The heads `rubi01_01_02_08Rule011XPowerTimesLinearPowerOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule011XPowerTimesLinearPowerOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.1.2.8 #85 -/
def rubi01_01_02_08Rule014XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule014XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:85"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))]) (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2))))))]
  independent := ["m", "c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int (-1)),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 200713
  description := "RUBI 1.1.2.8 #85"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:85" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#85"

/-- The heads `rubi01_01_02_08Rule014XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule014XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.1.2.8 #86 -/
def rubi01_01_02_08Rule015XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule015XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:86"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))))))]
  independent := ["m", "c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int (-1)),
    .int (.var "m"),
    .gt (.var "m") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 200714
  description := "RUBI 1.1.2.8 #86"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:86" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#86"

/-- The heads `rubi01_01_02_08Rule015XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule015XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.1.2.8 #87 -/
def rubi01_01_02_08Rule016XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule016XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:87"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.app2 .add (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.var "x")))))]
  independent := ["m", "c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 200715
  description := "RUBI 1.1.2.8 #87"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:87" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#87"

/-- The heads `rubi01_01_02_08Rule016XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule016XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.1.2.8 #95 -/
def rubi01_01_02_08Rule025XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule025XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:95"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.var "x")]) (.args [(.var "x")])) (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.var "x")]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.var "x")]) (.args [(.var "x")]))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.var "x")))))]
  independent := ["m", "c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 200724
  description := "RUBI 1.1.2.8 #95"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:95" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#95"

/-- The heads `rubi01_01_02_08Rule025XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule025XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.1.2.8 #101 -/
def rubi01_01_02_08Rule033XPowerTimesLinearTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule033XPowerTimesLinearTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:101"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "p")) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.var "x")))))]
  independent := ["e", "m", "c", "d", "a", "b", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)]
  priority := 200732
  description := "RUBI 1.1.2.8 #101"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:101" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#101"

/-- The heads `rubi01_01_02_08Rule033XPowerTimesLinearTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule033XPowerTimesLinearTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.2.8 #111 -/
def rubi01_01_02_08Rule044XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule044XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:111"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)])) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 4))) (.var "x")))))]
  independent := ["e", "m", "c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 200742
  description := "RUBI 1.1.2.8 #111"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:111" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#111"

/-- The heads `rubi01_01_02_08Rule044XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule044XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.1.2.8 #113 -/
def rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:113"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.pow (.var "d") (.int (-1))))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "c")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])))) (.pow (.pow (.var "d") (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int 2) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))))) (.pow (.pow (.var "d") (.int 2)) (.int (-1))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["m", "c", "d", "n", "a", "b", "p"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .int (.var "p"),
    .int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200745
  description := "RUBI 1.1.2.8 #113"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:113" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#113"

/-- The heads `rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 1.1.2.8 #152 -/
def rubi01_01_02_08Rule090XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule090XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:152"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "d") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)])))) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))))) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 4))) (.var "x")))))]
  independent := ["m", "c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 200786
  description := "RUBI 1.1.2.8 #152"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:152" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#152"

/-- The heads `rubi01_01_02_08Rule090XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule090XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.1.2.8 #153 -/
def rubi01_01_02_08Rule091XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_08Rule091XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:153"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")]))) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")]))) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.var "x")))))]
  independent := ["m", "c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int (-1)),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 200787
  description := "RUBI 1.1.2.8 #153"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:153" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#153"

/-- The heads `rubi01_01_02_08Rule091XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule091XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.1.2.8 #166 -/
def rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:166"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])))) (.pow (.var "e") (.int (-1))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int 2) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.pow (.pow (.var "e") (.int 2)) (.int (-1))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["e", "m", "c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .rat (.var "m"),
    .nint (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200800
  description := "RUBI 1.1.2.8 #166"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:166" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#166"

/-- The heads `rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

end

end OSR.Rubi
