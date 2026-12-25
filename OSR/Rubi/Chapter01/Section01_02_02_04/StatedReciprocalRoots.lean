module

public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.2.4: roots under one, variants

Rules with `y = 1/(b x)^(1/k)` in a form that RUBI doesn't print.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.4 #82 -/
def rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:82"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.int 2) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.pow (.pow (.var "f") (.int 2)) (.int (-1))))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int 2) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.pow (.pow (.var "f") (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 4) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.pow (.pow (.var "f") (.int 4)) (.int (-1))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.rat (.var "m"), .ne (.var "f") (.int 0)]
  priority := 202431
  description := "RUBI 1.2.2.4 #82"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:82" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#82"

/-- The heads of `rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected`. -/
noncomputable def rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 1.2.2.4 #83 -/
def rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:83"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.int 2) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.pow (.pow (.var "f") (.int 2)) (.int (-1))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 4) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.pow (.pow (.var "f") (.int 4)) (.int (-1))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "c", "p"]
  conditions := [.rat (.var "m"), .ne (.var "f") (.int 0)]
  priority := 202432
  description := "RUBI 1.2.2.4 #83"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:83" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#83"

/-- The heads of `rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected`. -/
noncomputable def rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.heads : List HeadSemantics := [OSR.Heads.denominator]

end OSR.Rubi
