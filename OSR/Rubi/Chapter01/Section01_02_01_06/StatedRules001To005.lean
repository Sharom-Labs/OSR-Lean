module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.1.6 P(x) (a+b x+c x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.8 #1 -/
def rubi01_02_01_06Rule001PolynomialTimesQuadraticPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_02_01_06Rule001PolynomialTimesQuadraticPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (a+b x+c x^2)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.var "p") (.int (-2))]
  priority := 202091
  description := "RUBI 1.2.1.8 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (a+b x+c x^2)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (a+b x+c x^2)^p.m#1"

/-- The heads `rubi01_02_01_06Rule001PolynomialTimesQuadraticPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_06Rule001PolynomialTimesQuadraticPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.1.8 #2 -/
def rubi01_02_01_06Rule002PolynomialTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_06Rule002PolynomialTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (a+b x+c x^2)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.var "x")]) (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202092
  description := "RUBI 1.2.1.8 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (a+b x+c x^2)^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (a+b x+c x^2)^p.m#2"

/-- The heads `rubi01_02_01_06Rule002PolynomialTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_06Rule002PolynomialTimesQuadraticPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, Heads.polynomialCoefficient]

/-- RUBI 1.2.1.6 #4 -/
def rubi01_02_01_06Rule004PolynomialTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_06Rule004PolynomialTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 P(x) (a+b x+c x^2)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)])))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 1)]))))))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202094
  description := "RUBI 1.2.1.6 #4"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 P(x) (a+b x+c x^2)^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 P(x) (a+b x+c x^2)^p.m#4"

/-- The heads `rubi01_02_01_06Rule004PolynomialTimesQuadraticPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_06Rule004PolynomialTimesQuadraticPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.2.1.6 #5 -/
def rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 P(x) (a+b x+c x^2)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.var "p"))) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.pow (.var "x") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  excluded := [(.var "x")]
  priority := 202095
  description := "RUBI 1.2.1.6 #5"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 P(x) (a+b x+c x^2)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 P(x) (a+b x+c x^2)^p.m#5"

/-- The heads `rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

end

end OSR.Rubi
