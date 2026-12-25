module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.2.6 #6 -/
def rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p.m:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "b") (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m")))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.int 2))]))) (.app2 .mul (.int (-1)) (.app2 .add (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])) (.app2 .mul (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])) (.pow (.var "x") (.int 2)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 5)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 7))) (.app2 .add (.app2 .mul (.var "b") (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))))) (.pow (.var "x") (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.var "m"))))))))]
  independent := ["m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .defined (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])),
    .defined (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))]
  priority := 202568
  description := "Rubi 4.17.3.0 1.2.2.6 #6"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p.m#6"

/-- The heads `rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.2.6 #8 -/
def rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "b") (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m")))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.int 2))]))) (.app2 .mul (.int (-1)) (.app2 .add (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])) (.app2 .mul (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])) (.pow (.var "x") (.int 2)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 5)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 7))) (.app2 .add (.app2 .mul (.var "b") (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))))) (.pow (.var "x") (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.var "m"))))))))]
  independent := ["m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .defined (.fn "e" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])),
    .defined (.fn "f" (.args [(.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))]
  priority := 202574
  description := "RUBI 1.2.2.6 #8"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p.m#8"

/-- The heads `rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
