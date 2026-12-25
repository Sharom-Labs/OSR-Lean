module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.3 #13 -/
def rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .mul (.var "d") (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.app2 .add (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.app2 .mul (.int (-1)) (.pow (.var "a") (.var "p")))), (.pow (.var "x") (.int 2))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "a") (.var "p"))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 202288
  description := "RUBI 1.2.2.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#13"

/-- The heads `rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient]

/-- RUBI 1.2.2.3 #14 -/
def rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .mul (.var "d") (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.app2 .add (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.app2 .mul (.int (-1)) (.pow (.var "a") (.var "p")))), (.pow (.var "x") (.int 2))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "a") (.var "p"))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))))))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 202289
  description := "RUBI 1.2.2.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#14"

/-- The heads `rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient]

/-- RUBI 1.2.2.3 #58 -/
def rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)]
  priority := 202290
  description := "RUBI 1.2.2.3 #58"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:58" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#58"

/-- The heads `rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.2.2.3 #59 -/
def rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))))))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)]
  priority := 202291
  description := "RUBI 1.2.2.3 #59"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:59" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#59"

/-- The heads `rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

/-- RUBI 1.2.2.3 #91 -/
def rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:91"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")]))]) (.args [(.int 2)]))))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 5)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")]))]) (.args [(.int 2)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 7))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")]))]) (.args [(.int 2)]))))) (.pow (.var "x") (.int 2))))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202336
  description := "RUBI 1.2.2.3 #91"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:91" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#91"

/-- The heads `rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient]

end

end OSR.Rubi
