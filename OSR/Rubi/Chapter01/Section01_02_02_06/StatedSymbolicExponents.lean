module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.2.6: substitutions with symbolic exponents, variants

With |y| for y, a power of y has a value also for y < 0 (`_corrected`); over ℝ, y = x^2 needs no odd exponent (`_real_exponent`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.6 #1, for real exponents that are no even integers -/
def rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionRealExponents : CalculusRule where
  id := "integration.rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionRealExponents"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.int 2)))]
  independent := ["m", "a", "b", "c", "p"]
  conditions := [.nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))]
  priority := 202564
  description := "RUBI 1.2.2.6 #1, for real exponents that are no even integers"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p.m#1"

/-- The heads of `rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionRealExponents`. -/
def rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionRealExponents.heads : List HeadSemantics := []

end OSR.Rubi
