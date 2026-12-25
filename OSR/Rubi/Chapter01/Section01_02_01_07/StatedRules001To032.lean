module

public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.9 #1 -/
def rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202128
  description := "RUBI 1.2.1.9 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#1"

/-- The heads `rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.identicallyEqual]

/-- RUBI 1.2.1.7 #3 -/
def rubi01_02_01_07Rule003LinearPowerTimesPolynomialTimesQuadraticPowerClosedForm : CalculusRule where
  id := "integration.rubi01_02_01_07Rule003LinearPowerTimesPolynomialTimesQuadraticPowerClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "P2" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int (-1))))
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202129
  description := "RUBI 1.2.1.7 #3"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p.m#3"

/-- The heads `rubi01_02_01_07Rule003LinearPowerTimesPolynomialTimesQuadraticPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule003LinearPowerTimesPolynomialTimesQuadraticPowerClosedForm.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.1.9 #3 -/
def rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.var "p") (.int (-2))]
  priority := 202130
  description := "RUBI 1.2.1.9 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#3"

/-- The heads `rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.1.9 #6 -/
def rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.var "e") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["e", "m", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202132
  description := "RUBI 1.2.1.9 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:6" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#6"

/-- The heads `rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.identicallyEqual]

/-- RUBI 1.2.1.9 #7 -/
def rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "x")))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202133
  description := "RUBI 1.2.1.9 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#7"

/-- The heads `rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.identicallyEqual]

/-- RUBI 1.2.1.7 #11 -/
def rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "x")))]) (.args [(.var "x")])) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "x")))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "x")))]) (.args [(.var "x")]))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 202134
  description := "RUBI 1.2.1.7 #11"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p.m#11"

/-- The heads `rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.2.1.9 #9 -/
def rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")])))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202135
  description := "RUBI 1.2.1.9 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:9" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#9"

/-- The heads `rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.1.7 #15 -/
def rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.var "x")))))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := 202136
  description := "RUBI 1.2.1.7 #15"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:15" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p.m#15"

/-- The heads `rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.1.9 #11 -/
def rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))) (.fn "Pq" (.args [(.var "x")]))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202137
  description := "RUBI 1.2.1.9 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#11"

/-- The heads `rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.1.7 #21 -/
def rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)])) (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)])))) (.var "x")))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.var "x")))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202139
  description := "RUBI 1.2.1.7 #21"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:21" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p.m#21"

/-- The heads `rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.2.1.7 #25 -/
def rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "e")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e")))))) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-1)) (.var "m"))) (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .add (.var "p") (.var "m")) (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")) (.var "m"))) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "p"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 4))) (.var "x")))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202141
  description := "RUBI 1.2.1.7 #25"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:25" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p.m#25"

/-- The heads `rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.2.1.7 #27 -/
def rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")]))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.var "x")))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202142
  description := "RUBI 1.2.1.7 #27"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:27" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p.m#27"

/-- The heads `rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.2.1.7 #29 -/
def rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.var "p"))) (.var "x")))))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := 202143
  description := "RUBI 1.2.1.7 #29"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:29" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p.m#29"

/-- The heads `rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.1.7 #31 -/
def rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion : CalculusRule where
  id := "integration.rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.pow (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .mul (.pow (.var "e") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202144
  description := "RUBI 1.2.1.7 #31"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:31" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p.m#31"

/-- The heads `rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

end

end OSR.Rubi
