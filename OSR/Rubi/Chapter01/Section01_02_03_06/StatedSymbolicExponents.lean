module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.3.6: substitutions with symbolic exponents, variants

With |y| for y, a power of y has a value also for y < 0 (`_corrected`); over ℝ, y = x^2 needs no odd exponent (`_real_exponent`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.6 #20, with absolute values -/
def rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app1 .abs (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "v0", "v1", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "u1") (.var "v0")))) (.int 0), .ne (.var "v1") (.int 0)]
  priority := 202991
  description := "RUBI 1.2.3.6 #20, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:20" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#20"

/-- The heads of `rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitutionCorrected`. -/
noncomputable def rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitutionCorrected.heads : List HeadSemantics := []

end OSR.Rubi
