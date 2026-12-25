module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.8: substitutions with symbolic exponents, variants

With |y| for y, a power of y has a value also for y < 0 (`_corrected`); over ℝ, y = x^2 needs no odd exponent (`_real_exponent`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.8 #15, with absolute values -/
def rubi01_01_03_08Rule029LinearPowerTimesPolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_01_03_08Rule029LinearPowerTimesPolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app1 .abs (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "v0", "v1", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "u1") (.var "v0")))) (.int 0), .ne (.var "v1") (.int 0)]
  priority := 201410
  description := "RUBI 1.1.3.8 #15, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:15" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#15"

/-- The heads of `rubi01_01_03_08Rule029LinearPowerTimesPolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitutionCorrected`. -/
noncomputable def rubi01_01_03_08Rule029LinearPowerTimesPolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitutionCorrected.heads : List HeadSemantics := []

end OSR.Rubi
