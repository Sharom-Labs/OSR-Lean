module

public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.9 #2 -/
def rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200945
  description := "RUBI 1.2.1.9 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#2"

/-- The heads `rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.identicallyEqual]

/-- RUBI 1.1.2.12 #2 -/
def rubi01_01_02_12Rule002LinearPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_12Rule002LinearPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "P2" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int (-1))))
  independent := ["d", "e", "m", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200946
  description := "RUBI 1.1.2.12 #2"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m#2"

/-- The heads `rubi01_01_02_12Rule002LinearPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule002LinearPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.1.9 #4 -/
def rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.var "p") (.int (-2))]
  priority := 200947
  description := "RUBI 1.2.1.9 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#4"

/-- The heads `rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.1.9 #8 -/
def rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["d", "e", "m", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "x")))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200948
  description := "RUBI 1.2.1.9 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#8"

/-- The heads `rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.identicallyEqual]

/-- RUBI 1.1.2.12 #5 -/
def rubi01_01_02_12Rule005LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_12Rule005LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")))]) (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))))))]
  independent := ["d", "e", "m", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 200949
  description := "RUBI 1.1.2.12 #5"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:5" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m#5"

/-- The heads `rubi01_01_02_12Rule005LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule005LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.2.1.9 #10 -/
def rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")])))))]
  independent := ["d", "e", "m", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200950
  description := "RUBI 1.2.1.9 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:10" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#10"

/-- The heads `rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.2.12 #7 -/
def rubi01_01_02_12Rule007LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_12Rule007LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "x")))))))]
  independent := ["d", "e", "m", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := 200951
  description := "RUBI 1.1.2.12 #7"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:7" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m#7"

/-- The heads `rubi01_01_02_12Rule007LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule007LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.1.9 #12 -/
def rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))) (.fn "Pq" (.args [(.var "x")]))))]
  independent := ["d", "e", "m", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200952
  description := "RUBI 1.2.1.9 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#12"

/-- The heads `rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.1.2.12 #10 -/
def rubi01_01_02_12Rule010LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_12Rule010LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))) (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.var "x")))))]
  independent := ["d", "e", "m", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 200954
  description := "RUBI 1.1.2.12 #10"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:10" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m#10"

/-- The heads `rubi01_01_02_12Rule010LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule010LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.1.2.12 #12 -/
def rubi01_01_02_12Rule012LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_12Rule012LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "e") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)])))) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 4))) (.var "x")))))]
  independent := ["d", "e", "m", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 200956
  description := "RUBI 1.1.2.12 #12"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:12" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m#12"

/-- The heads `rubi01_01_02_12Rule012LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule012LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.1.2.12 #13 -/
def rubi01_01_02_12Rule013LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_12Rule013LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.var "x")))))]
  independent := ["d", "e", "m", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 200957
  description := "RUBI 1.1.2.12 #13"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:13" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m#13"

/-- The heads `rubi01_01_02_12Rule013LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule013LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.1.2.12 #14 -/
def rubi01_01_02_12Rule015LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_12Rule015LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.var "p"))) (.var "x")))))))]
  independent := ["d", "e", "m", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := 200959
  description := "RUBI 1.1.2.12 #14"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:14" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m#14"

/-- The heads `rubi01_01_02_12Rule015LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule015LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.2.12 #15 -/
def rubi01_01_02_12Rule016LinearPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion : CalculusRule where
  id := "integration.rubi01_01_02_12Rule016LinearPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.pow (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .mul (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))))))]
  independent := ["d", "e", "m", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 200960
  description := "RUBI 1.1.2.12 #15"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:15" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m#15"

/-- The heads `rubi01_01_02_12Rule016LinearPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_12Rule016LinearPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

end

end OSR.Rubi
