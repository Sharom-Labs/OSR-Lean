module

public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.2.7 #1 -/
def rubi01_02_02_07Rule001QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction : CalculusRule where
  id := "integration.rubi01_02_02_07Rule001QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "e")))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.var "q"))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "q"))) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "q"))))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.int 0)]
  priority := 202576
  description := "Rubi 4.17.3.0 1.2.2.7 #1"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#1"

/-- The heads `rubi01_02_02_07Rule001QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule001QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Rubi 4.17.3.0 1.2.2.7 #2 -/
def rubi01_02_02_07Rule002QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction : CalculusRule where
  id := "integration.rubi01_02_02_07Rule002QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "e")))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.var "q"))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.int 0)]
  priority := 202577
  description := "Rubi 4.17.3.0 1.2.2.7 #2"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#2"

/-- The heads `rubi01_02_02_07Rule002QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule002QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Rubi 4.17.3.0 1.2.2.7 #3 -/
def rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction : CalculusRule where
  id := "integration.rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e")))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.var "q") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "e"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "q") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.var "q") (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "q") (.int 1))))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202578
  description := "Rubi 4.17.3.0 1.2.2.7 #3"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#3"

/-- The heads `rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Rubi 4.17.3.0 1.2.2.7 #4 -/
def rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction : CalculusRule where
  id := "integration.rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e")))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "q") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")))) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202579
  description := "Rubi 4.17.3.0 1.2.2.7 #4"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#4"

/-- The heads `rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Rubi 4.17.3.0 1.2.2.7 #23 -/
def rubi01_02_02_07Rule023PolynomialInXSquaredTimesTwoPolynomialPowersExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07Rule023PolynomialInXSquaredTimesTwoPolynomialPowersExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0)]
  priority := 202598
  description := "Rubi 4.17.3.0 1.2.2.7 #23"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#23"

/-- The heads `rubi01_02_02_07Rule023PolynomialInXSquaredTimesTwoPolynomialPowersExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule023PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Rubi 4.17.3.0 1.2.2.7 #24 -/
def rubi01_02_02_07Rule024PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07Rule024PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0)]
  priority := 202599
  description := "Rubi 4.17.3.0 1.2.2.7 #24"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#24"

/-- The heads `rubi01_02_02_07Rule024PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule024PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Rubi 4.17.3.0 1.2.2.7 #25 -/
def rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202600
  description := "Rubi 4.17.3.0 1.2.2.7 #25"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#25"

/-- The heads `rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Rubi 4.17.3.0 1.2.2.7 #26 -/
def rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202601
  description := "Rubi 4.17.3.0 1.2.2.7 #26"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#26"

/-- The heads `rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Rubi 4.17.3.0 1.2.2.7 #27 -/
def rubi01_02_02_07Rule027PolynomialInXSquaredTimesTwoPolynomialPowersExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07Rule027PolynomialInXSquaredTimesTwoPolynomialPowersExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0)]
  priority := 202602
  description := "Rubi 4.17.3.0 1.2.2.7 #27"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#27"

/-- The heads `rubi01_02_02_07Rule027PolynomialInXSquaredTimesTwoPolynomialPowersExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule027PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Rubi 4.17.3.0 1.2.2.7 #28 -/
def rubi01_02_02_07Rule028PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07Rule028PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0)]
  priority := 202603
  description := "Rubi 4.17.3.0 1.2.2.7 #28"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#28"

/-- The heads `rubi01_02_02_07Rule028PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule028PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #1 -/
def rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.fn "Px" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.int 2)))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 202606
  description := "RUBI 1.2.2.7 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#1"

/-- The heads `rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 1.2.2.7 #32 -/
def rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.fn "Px" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.int 2)))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 202607
  description := "Rubi 4.17.3.0 1.2.2.7 #32"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#32"

/-- The heads `rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 1.2.2.7 #33 -/
def rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Pr" (.args [(.var "x")])) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .mul (.int 2) (.var "k"))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.pow (.int 2) (.int (-1)))) (.int 1))])) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int 2) (.var "k")) (.int 1))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.int 1)) (.pow (.int 2) (.int (-1))))])) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202608
  description := "Rubi 4.17.3.0 1.2.2.7 #33"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#33"

/-- The heads `rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.2.2.7 #34 -/
def rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Pr" (.args [(.var "x")])) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .mul (.int 2) (.var "k"))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.pow (.int 2) (.int (-1)))) (.int 1))])) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int 2) (.var "k")) (.int 1))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.int 1)) (.pow (.int 2) (.int (-1))))])) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "q", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202609
  description := "Rubi 4.17.3.0 1.2.2.7 #34"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#34"

/-- The heads `rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.7 #21 -/
def rubi01_02_02_07Rule035PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction : CalculusRule where
  id := "integration.rubi01_02_02_07Rule035PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.var "m") (.int 1))))))) (.pow (.var "x") (.int 4))))))]
  independent := ["m", "d", "e", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 202610
  description := "RUBI 1.2.2.7 #21"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:21" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#21"

/-- The heads `rubi01_02_02_07Rule035PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule035PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #22 -/
def rubi01_02_02_07Rule036PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction : CalculusRule where
  id := "integration.rubi01_02_02_07Rule036PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "a")) (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "c")) (.var "d")) (.app2 .add (.var "m") (.int 1))))) (.pow (.var "x") (.int 4))))))]
  independent := ["m", "d", "e", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 202611
  description := "RUBI 1.2.2.7 #22"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:22" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#22"

/-- The heads `rubi01_02_02_07Rule036PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule036PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #23 -/
def rubi01_02_02_07Rule037PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction : CalculusRule where
  id := "integration.rubi01_02_02_07Rule037PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2)))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.var "m") (.int 3)))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 3))) (.pow (.var "x") (.int 4))))))]
  independent := ["m", "d", "e", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 202612
  description := "RUBI 1.2.2.7 #23"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:23" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#23"

/-- The heads `rubi01_02_02_07Rule037PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule037PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #24 -/
def rubi01_02_02_07Rule038PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction : CalculusRule where
  id := "integration.rubi01_02_02_07Rule038PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "a")) (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "c")) (.var "d")) (.app2 .add (.var "m") (.int 3)))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 3))) (.pow (.var "x") (.int 4))))))]
  independent := ["m", "d", "e", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 202613
  description := "RUBI 1.2.2.7 #24"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:24" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#24"

/-- The heads `rubi01_02_02_07Rule038PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule038PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #43 -/
def rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Pr" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.var "I2"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .mul (.int 2) (.var "k"))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.pow (.int 2) (.int (-1))))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int 2) (.var "k")) (.int 1))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202622
  description := "RUBI 1.2.2.7 #43"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:43" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#43"

/-- The heads `rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.2.2.7 #48 -/
def rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Pr" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.var "I2"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .mul (.int 2) (.var "k"))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.pow (.int 2) (.int (-1))))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int 2) (.var "k")) (.int 1))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202623
  description := "Rubi 4.17.3.0 1.2.2.7 #48"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#48"

/-- The heads `rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.7 #7 -/
def rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202635
  description := "RUBI 1.2.2.7 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#7"

/-- The heads `rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.2.7 #8 -/
def rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202636
  description := "RUBI 1.2.2.7 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#8"

/-- The heads `rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.2.7 #17 -/
def rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.var "q"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202645
  description := "RUBI 1.2.2.7 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:17" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#17"

/-- The heads `rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.2.7 #18 -/
def rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.var "q"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202646
  description := "RUBI 1.2.2.7 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:18" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#18"

/-- The heads `rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.2.7 #25 -/
def rubi01_02_02_07UnreleasedRule025QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction : CalculusRule where
  id := "integration.rubi01_02_02_07UnreleasedRule025QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "e")))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.var "q"))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "q"))) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "q"))))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.int 0)]
  priority := 202647
  description := "RUBI 1.2.2.7 #25"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:25" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#25"

/-- The heads `rubi01_02_02_07UnreleasedRule025QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07UnreleasedRule025QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #26 -/
def rubi01_02_02_07UnreleasedRule026QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction : CalculusRule where
  id := "integration.rubi01_02_02_07UnreleasedRule026QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "e")))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.var "q"))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.int 0)]
  priority := 202648
  description := "RUBI 1.2.2.7 #26"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:26" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#26"

/-- The heads `rubi01_02_02_07UnreleasedRule026QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07UnreleasedRule026QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #27 -/
def rubi01_02_02_07UnreleasedRule027QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction : CalculusRule where
  id := "integration.rubi01_02_02_07UnreleasedRule027QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e")))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.var "q") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "e"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "q") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.var "q") (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "q") (.int 1))))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202649
  description := "RUBI 1.2.2.7 #27"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:27" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#27"

/-- The heads `rubi01_02_02_07UnreleasedRule027QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07UnreleasedRule027QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #28 -/
def rubi01_02_02_07UnreleasedRule028QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction : CalculusRule where
  id := "integration.rubi01_02_02_07UnreleasedRule028QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e")))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "q") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")))) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202650
  description := "RUBI 1.2.2.7 #28"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:28" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#28"

/-- The heads `rubi01_02_02_07UnreleasedRule028QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07UnreleasedRule028QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #35 -/
def rubi01_02_02_07UnreleasedRule035PolynomialInXSquaredTimesTwoPolynomialPowersExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07UnreleasedRule035PolynomialInXSquaredTimesTwoPolynomialPowersExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0)]
  priority := 202655
  description := "RUBI 1.2.2.7 #35"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:35" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#35"

/-- The heads `rubi01_02_02_07UnreleasedRule035PolynomialInXSquaredTimesTwoPolynomialPowersExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07UnreleasedRule035PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #36 -/
def rubi01_02_02_07UnreleasedRule036PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07UnreleasedRule036PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0)]
  priority := 202656
  description := "RUBI 1.2.2.7 #36"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:36" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#36"

/-- The heads `rubi01_02_02_07UnreleasedRule036PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07UnreleasedRule036PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #37 -/
def rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202657
  description := "RUBI 1.2.2.7 #37"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:37" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#37"

/-- The heads `rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #38 -/
def rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202658
  description := "RUBI 1.2.2.7 #38"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:38" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#38"

/-- The heads `rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #39 -/
def rubi01_02_02_07UnreleasedRule039PolynomialInXSquaredTimesTwoPolynomialPowersExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07UnreleasedRule039PolynomialInXSquaredTimesTwoPolynomialPowersExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0)]
  priority := 202659
  description := "RUBI 1.2.2.7 #39"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:39" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#39"

/-- The heads `rubi01_02_02_07UnreleasedRule039PolynomialInXSquaredTimesTwoPolynomialPowersExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07UnreleasedRule039PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.2.7 #40 -/
def rubi01_02_02_07UnreleasedRule040PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_02_07UnreleasedRule040PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "e") (.int 0)]
  priority := 202660
  description := "RUBI 1.2.2.7 #40"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:40" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#40"

/-- The heads `rubi01_02_02_07UnreleasedRule040PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07UnreleasedRule040PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

end

end OSR.Rubi
