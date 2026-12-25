module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.2.4: substitutions with symbolic exponents, variants

With |y| for y, a power of y has a value also for y < 0 (`_corrected`); over ℝ, y = x^2 needs no odd exponent (`_real_exponent`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.4 #23, for real exponents that are no even integers -/
def rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionRealExponents : CalculusRule where
  id := "integration.rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionRealExponents"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.int 2)))]
  independent := ["m", "a", "b", "p", "c", "d"]
  conditions := [.nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))]
  priority := 200519
  description := "RUBI 1.1.2.4 #23, for real exponents that are no even integers"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:23" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m#23"

end OSR.Rubi
