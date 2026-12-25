module

public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.13 #1 -/
def rubi01_01_02_13Rule001PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_02_13Rule001PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")])), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["e", "m", "c", "d", "n", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")])), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200961
  description := "RUBI 1.1.2.13 #1"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:1" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p.m#1"

/-- The heads `rubi01_01_02_13Rule001PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_13Rule001PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.identicallyEqual]

/-- RUBI 1.1.2.13 #2 -/
def rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion : CalculusRule where
  id := "integration.rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")])), (.var "x")]) (.args [(.var "x")])) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")])), (.var "x")]) (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 200962
  description := "RUBI 1.1.2.13 #2"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p.m#2"

/-- The heads `rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.1.2.13 #3 -/
def rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.fn "Px" (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))))) (.pow (.var "x") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.pow (.var "x") (.int 2))))))))]
  independent := ["e", "m", "c", "d", "a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 200963
  description := "RUBI 1.1.2.13 #3"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p.m#3"

/-- The heads `rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient]

/-- RUBI 1.1.2.13 #4 -/
def rubi01_01_02_13Rule004PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_01_02_13Rule004PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["e", "m", "c", "d", "n", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .or (.int (.var "p")) (.int (.app2 .mul (.int 2) (.var "p"))),
    .or (.int (.var "p")) (.int (.var "m")),
    .or (.int (.var "p")) (.int (.var "n")),
    .or (.int (.var "p")) (.gt (.int 0) (.var "n"))]
  priority := 200964
  description := "RUBI 1.1.2.13 #4"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:4" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p.m#4"

/-- The heads `rubi01_01_02_13Rule004PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_13Rule004PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.1.2.13 #6 -/
def rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion : CalculusRule where
  id := "integration.rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")])), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")])) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")])), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]) (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["e", "m", "c", "d", "n", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 200966
  description := "RUBI 1.1.2.13 #6"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:6" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p.m#6"

/-- The heads `rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

end

end OSR.Rubi
