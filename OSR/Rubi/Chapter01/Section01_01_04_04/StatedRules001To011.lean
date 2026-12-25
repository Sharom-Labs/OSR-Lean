module

public import OSR.Heads.GCD
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.4.4 #9 -/
def rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution : CalculusRule where
  id := "integration.rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "Pq" (.args [(.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n")))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "j")))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["n", "a", "j", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "n") (.var "j"),
    .rat (.var "j"),
    .rat (.var "n"),
    .int (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))),
    .gt (.var "n") (.int (-1)),
    .gt (.int 1) (.var "n"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201459
  description := "RUBI 1.1.4.4 #9"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:9" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#9"

/-- The heads `rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.denominator]

/-- RUBI 1.1.4.4 #1 -/
def rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution : CalculusRule where
  id := "integration.rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.var "b") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "n", "a", "j", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "n") (.var "j"),
    .int (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201460
  description := "RUBI 1.1.4.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:1" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#1"

/-- The heads `rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.1.4.4 #10 -/
def rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution : CalculusRule where
  id := "integration.rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "Pq" (.args [(.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.var "j") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")]))))]
  independent := ["m", "n", "a", "j", "b", "p"]
  conditions := [.int (.var "n"), .int (.var "m"), .or (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (.ne (.var "n") (.int 0)), .int (.app2 .mul (.var "j") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1))))]
  priority := 201463
  description := "RUBI 1.1.4.4 #10"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:10" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#10"

/-- The heads `rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads : List HeadSemantics := [OSR.Heads.greatestCommonDivisor]

/-- RUBI 1.1.4.4 #4 -/
def rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution : CalculusRule where
  id := "integration.rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.pow (.var "x") (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.var "j") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))]
  independent := ["m", "n", "a", "j", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "n") (.var "j"),
    .int (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .nint (.var "n"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201465
  description := "RUBI 1.1.4.4 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:4" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#4"

/-- The heads `rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.1.4.4 #7 -/
def rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated : CalculusRule where
  id := "integration.rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "n") (.var "j"),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201468
  description := "RUBI 1.1.4.4 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:7" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#7"

/-- The heads `rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.1.4.4 #8 -/
def rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated : CalculusRule where
  id := "integration.rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "n") (.var "j"),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201469
  description := "RUBI 1.1.4.4 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:8" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#8"

/-- The heads `rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
