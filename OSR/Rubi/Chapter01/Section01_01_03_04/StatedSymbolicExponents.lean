module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.4: substitutions with symbolic exponents, variants

With |y| for y, a power of y has a value also for y < 0 (`_corrected`); over ℝ, y = x^2 needs no odd exponent (`_real_exponent`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.4 #68, with absolute values -/
def rubi01_01_03_04Rule076LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_01_03_04Rule076LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:68"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app1 .abs (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "n", "p", "c", "d", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "u1") (.var "v0")))) (.int 0), .ne (.var "v1") (.int 0)]
  priority := 201264
  description := "RUBI 1.1.3.4 #68, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:68" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#68"

/-- The heads of `rubi01_01_03_04Rule076LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionCorrected`. -/
noncomputable def rubi01_01_03_04Rule076LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #53, with absolute values -/
def rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:53"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "q"))) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := []
  priority := 201249
  description := "RUBI 1.1.3.4 #53, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:53" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#53"

/-- The heads of `rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitutionCorrected`. -/
noncomputable def rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads : List HeadSemantics := []

end OSR.Rubi
