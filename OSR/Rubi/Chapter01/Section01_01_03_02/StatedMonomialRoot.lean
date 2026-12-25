module

public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.2: substitution of a root of a monomial, variants

Rules with `y = (c x^q)^(1/q)` under other conditions than RUBI's.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.2 #84, over the complex numbers -/
def rubi01_01_03_02Rule109XPowerTimesBinomialPowerSubstitutionLargeExponents : CalculusRule where
  id := "integration.rubi01_01_03_02Rule109XPowerTimesBinomialPowerSubstitutionLargeExponents"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:84"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))))]
  independent := ["d", "m", "a", "b", "c", "q", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.var "q")), .nint (.var "n"), .ne (.var "q") (.int 0), .or (.int (.var "m")) (.ge (.int 1) (.pow (.var "q") (.int (-1)))), .or (.int (.var "m")) (.ge (.pow (.var "q") (.int (-1))) (.int (-1)))]
  priority := 201132
  description := "RUBI 1.1.3.2 #84, over the complex numbers"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:84" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#84"

/-- RUBI 1.1.3.2 #85, over the complex numbers -/
def rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionSmallExponents : CalculusRule where
  id := "integration.rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionSmallExponents"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:85"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1))))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c", "q", "n", "p"]
  conditions := [.nint (.var "n"), .gt (.var "c") (.int 0), .ne (.var "q") (.int 0), .ge (.int 1) (.var "q"), .ge (.var "q") (.int (-1)), .ge (.int 1) (.app2 .mul (.var "n") (.var "q")), .ge (.app2 .mul (.var "n") (.var "q")) (.int (-1))]
  priority := 201134
  description := "RUBI 1.1.3.2 #85, over the complex numbers"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:85" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#85"

/-- RUBI 1.1.3.2 #110, over the complex numbers -/
def rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionSmallExponents : CalculusRule where
  id := "integration.rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionSmallExponents"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:110"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c", "q", "n", "p"]
  conditions := [.rat (.var "n"), .nint (.var "n"), .gt (.var "c") (.int 0), .ne (.var "q") (.int 0), .ge (.int 1) (.var "q"), .ge (.var "q") (.int (-1))]
  priority := 201133
  description := "RUBI 1.1.3.2 #110, over the complex numbers"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:110" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#110"

/-- The heads of `rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionSmallExponents`. -/
noncomputable def rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 1.1.3.2 #84, for a positive coefficient -/
def rubi01_01_03_02Rule109XPowerTimesBinomialPowerSubstitutionPositiveCoefficient : CalculusRule where
  id := "integration.rubi01_01_03_02Rule109XPowerTimesBinomialPowerSubstitutionPositiveCoefficient"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:84"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))))]
  independent := ["d", "m", "a", "b", "c", "q", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.var "q")), .gt (.var "c") (.int 0), .or (.nint (.var "q")) (.int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))), .ne (.var "q") (.int 0)]
  priority := 201132
  description := "RUBI 1.1.3.2 #84, for a positive coefficient"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:84" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#84"

/-- RUBI 1.1.3.2 #85, for both signs of x -/
def rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm : CalculusRule where
  id := "integration.rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:85"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app1 .abs (.var "x")) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.pow (.pow (.app2 .mul (.app1 .abs (.var "d")) (.app1 .abs (.var "x"))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app1 .abs (.var "d")) (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "c")) (.var "n"))) (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.app1 .abs (.var "x")))]
  independent := ["d", "m", "a", "b", "c", "q", "n", "p"]
  conditions := [.nint (.var "n")]
  priority := 201134
  description := "RUBI 1.1.3.2 #85, for both signs of x"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:85" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#85"

/-- The heads of `rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm`. -/
noncomputable def rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #110, for both signs of x -/
def rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm : CalculusRule where
  id := "integration.rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:110"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app1 .abs (.var "x")) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.pow (.pow (.app2 .mul (.app1 .abs (.var "d")) (.app1 .abs (.var "x"))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.app2 .mul (.pow (.app2 .mul (.app1 .abs (.var "d")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "c")) (.var "n"))) (.pow (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))))]
  substs := [("I1", (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["d", "m", "a", "b", "c", "q", "n", "p"]
  conditions := [.rat (.var "n"), .nint (.var "n")]
  priority := 201133
  description := "RUBI 1.1.3.2 #110, for both signs of x"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:110" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#110"

/-- The heads of `rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm`. -/
noncomputable def rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm.heads : List HeadSemantics := [OSR.Heads.denominator]

end OSR.Rubi
