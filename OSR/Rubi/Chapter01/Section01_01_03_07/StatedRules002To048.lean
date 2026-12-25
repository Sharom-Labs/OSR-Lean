module

public import OSR.Heads.Derivative
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.7 P(x) (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.7 #1 -/
def rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .or (.int (.var "p")) (.eq (.var "n") (.int 1)),
    .or (.gt (.var "p") (.int 0)) (.eq (.var "n") (.int 1))]
  priority := 201331
  description := "RUBI 1.1.3.7 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:1" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#1"

/-- The heads `rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.1.3.7 #2 -/
def rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.var "x")]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201332
  description := "RUBI 1.1.3.7 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#2"

/-- The heads `rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, Heads.polynomialCoefficient]

/-- RUBI 1.1.3.7 #3 -/
def rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ge (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.var "n"),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201333
  description := "RUBI 1.1.3.7 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#3"

/-- The heads `rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual]

/-- RUBI 1.1.3.7 #4 -/
def rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.fn "Pq" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.var "x") (.fn "Pq" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 201336
  description := "RUBI 1.1.3.7 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:4" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#4"

/-- The heads `rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.derivative]

/-- RUBI 1.1.3.7 #19 -/
def rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.fn "P4" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)]))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [])) (.int 4),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201337
  description := "RUBI 1.1.3.7 #19"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:19" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#19"

/-- The heads `rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #20 -/
def rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.fn "P6" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 6)]))) (.pow (.var "x") (.int 3))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [])) (.int 6),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 6)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 5)])) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 6)])))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 4)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201338
  description := "RUBI 1.1.3.7 #20"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:20" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#20"

/-- The heads `rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #23 -/
def rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting : CalculusRule where
  id := "integration.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "b") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 3))) (.app2 .mul (.var "a") (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 3)))) (.int 0)]
  priority := 201343
  description := "RUBI 1.1.3.7 #23"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:23" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#23"

/-- The heads `rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #24 -/
def rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "b") (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.var "b") (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "a") (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0)]
  priority := 201344
  description := "RUBI 1.1.3.7 #24"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:24" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#24"

/-- The heads `rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #25 -/
def rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "b") (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0)]
  priority := 201345
  description := "RUBI 1.1.3.7 #25"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:25" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#25"

/-- The heads `rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #26 -/
def rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "b") (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.var "b") (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0)]
  priority := 201346
  description := "RUBI 1.1.3.7 #26"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:26" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#26"

/-- The heads `rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #27 -/
def rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "b") (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "a") (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0)]
  priority := 201347
  description := "RUBI 1.1.3.7 #27"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:27" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#27"

/-- The heads `rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #28 -/
def rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "b") (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0)]
  priority := 201348
  description := "RUBI 1.1.3.7 #28"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:28" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#28"

/-- The heads `rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #29 -/
def rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "b") (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0)]
  priority := 201349
  description := "RUBI 1.1.3.7 #29"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:29" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#29"

/-- The heads `rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #30 -/
def rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "b") (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0)]
  priority := 201350
  description := "RUBI 1.1.3.7 #30"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:30" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#30"

/-- The heads `rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #31 -/
def rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "b") (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0)]
  priority := 201351
  description := "RUBI 1.1.3.7 #31"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:31" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#31"

/-- The heads `rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #32 -/
def rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []))]
  priority := 201352
  description := "RUBI 1.1.3.7 #32"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:32" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#32"

/-- The heads `rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #33 -/
def rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting : CalculusRule where
  id := "integration.rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.var "a") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201353
  description := "RUBI 1.1.3.7 #33"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:33" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#33"

/-- The heads `rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #34 -/
def rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting : CalculusRule where
  id := "integration.rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "a") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201354
  description := "RUBI 1.1.3.7 #34"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:34" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#34"

/-- The heads `rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #35 -/
def rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))))) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201355
  description := "RUBI 1.1.3.7 #35"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:35" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#35"

/-- The heads `rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #36 -/
def rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))))) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))))) (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201356
  description := "RUBI 1.1.3.7 #36"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:36" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#36"

/-- The heads `rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #8 -/
def rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.int 0)])) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .add (.fn "Pq" (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.int 0)])))) (.pow (.var "x") (.int (-1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]
  priority := 201366
  description := "RUBI 1.1.3.7 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:8" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#8"

/-- The heads `rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient]

/-- RUBI 1.1.3.7 #9 -/
def rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))])) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .add (.fn "Pq" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 201368
  description := "RUBI 1.1.3.7 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:9" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#9"

/-- The heads `rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient]

/-- RUBI 1.1.3.7 #10 -/
def rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated : CalculusRule where
  id := "integration.rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n")]
  priority := 201369
  description := "RUBI 1.1.3.7 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:10" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#10"

/-- The heads `rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.1.3.7 #44 -/
def rubi01_01_03_07Rule041PolynomialTimesBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_03_07Rule041PolynomialTimesBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.pow (.var "x") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.app2 .add (.fn "Pq" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.pow (.var "x") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "n")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0)]
  priority := 201370
  description := "RUBI 1.1.3.7 #44"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:44" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#44"

/-- The heads `rubi01_01_03_07Rule041PolynomialTimesBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule041PolynomialTimesBinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.1.3.7 #14 -/
def rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a1") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "a2") (.int 0)),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 201377
  description := "RUBI 1.1.3.7 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#14"

/-- The heads `rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
