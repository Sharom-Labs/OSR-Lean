module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.11 P(x) (c x)^m (a+b x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.11 #6 -/
def rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.11 P(x) (c x)^m (a+b x^2)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.fn "f" (.args [(.var "c"), (.var "m"), (.var "a"), (.var "b"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "e" (.args [(.var "c"), (.var "m"), (.var "a"), (.var "b"), (.var "p")]))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .mul (.int (-1)) (.var "m")))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .add (.fn "e" (.args [(.var "c"), (.var "m"), (.var "a"), (.var "b"), (.var "p")])) (.app2 .mul (.fn "f" (.args [(.var "c"), (.var "m"), (.var "a"), (.var "b"), (.var "p")])) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.fn "e" (.args [(.var "c"), (.var "m"), (.var "a"), (.var "b"), (.var "p")])) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .mul (.int (-1)) (.var "m")))))))]
  independent := ["c", "m", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .defined (.fn "e" (.args [(.var "c"), (.var "m"), (.var "a"), (.var "b"), (.var "p")])),
    .defined (.fn "f" (.args [(.var "c"), (.var "m"), (.var "a"), (.var "b"), (.var "p")]))]
  priority := 200940
  description := "RUBI 1.1.2.11 #6"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.11 P(x) (c x)^m (a+b x^2)^p:6" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.11 P(x) (c x)^m (a+b x^2)^p.m#6"

/-- The heads `rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
