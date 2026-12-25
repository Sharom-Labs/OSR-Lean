module

public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.8 #1 -/
def rubi01_02_01_08Rule001PolynomialTimesTwoLinearPowersTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_08Rule001PolynomialTimesTwoLinearPowersTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202145
  description := "RUBI 1.2.1.8 #1"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#1"

/-- The heads `rubi01_02_01_08Rule001PolynomialTimesTwoLinearPowersTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_08Rule001PolynomialTimesTwoLinearPowersTimesQuadraticPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, Heads.identicallyEqual]

/-- RUBI 1.2.1.8 #2 -/
def rubi01_02_01_08Rule002PolynomialTimesTwoLinearPowersTimesQuadraticPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_02_01_08Rule002PolynomialTimesTwoLinearPowersTimesQuadraticPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c", "p"]
  conditions := []
  priority := 202146
  description := "RUBI 1.2.1.8 #2"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#2"

/-- The heads `rubi01_02_01_08Rule002PolynomialTimesTwoLinearPowersTimesQuadraticPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_08Rule002PolynomialTimesTwoLinearPowersTimesQuadraticPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.1.8 #3 -/
def rubi01_02_01_08Rule003PolynomialTimesTwoLinearPowersTimesQuadraticPowerExpansion : CalculusRule where
  id := "integration.rubi01_02_01_08Rule003PolynomialTimesTwoLinearPowersTimesQuadraticPowerExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")])) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")])), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]) (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 202147
  description := "RUBI 1.2.1.8 #3"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#3"

/-- The heads `rubi01_02_01_08Rule003PolynomialTimesTwoLinearPowersTimesQuadraticPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_08Rule003PolynomialTimesTwoLinearPowersTimesQuadraticPowerExpansion.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

end

end OSR.Rubi
