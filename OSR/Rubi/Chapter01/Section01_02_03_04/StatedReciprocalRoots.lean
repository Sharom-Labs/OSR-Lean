module

public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.3.4: roots under one, variants

Rules with `y = 1/(b x)^(1/k)` in a form that RUBI doesn't print.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.4 #108 -/
def rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:108"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.pow (.pow (.var "f") (.var "n")) (.int (-1))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.var "n")))) (.pow (.pow (.var "f") (.app2 .mul (.int 2) (.var "n"))) (.int (-1))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "n", "q", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .rat (.var "m"), .ne (.var "f") (.int 0), .or (.int (.var "n")) (.gt (.var "f") (.int 0))]
  priority := 202835
  description := "RUBI 1.2.3.4 #108"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:108" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#108"

/-- The heads of `rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected`. -/
noncomputable def rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads : List HeadSemantics := [OSR.Heads.denominator]

end OSR.Rubi
