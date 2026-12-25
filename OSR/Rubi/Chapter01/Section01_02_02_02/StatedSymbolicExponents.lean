module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.2.2: substitutions with symbolic exponents, variants

With |y| for y, a power of y has a value also for y < 0 (`_corrected`); over ℝ, y = x^2 needs no odd exponent (`_real_exponent`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.2 #21, with absolute values -/
def rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app1 .abs (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.int 2))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "u1") (.var "v0")))) (.int 0), .ne (.var "v1") (.int 0)]
  priority := 202262
  description := "RUBI 1.2.2.2 #21, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:21" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#21"

/-- The heads of `rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitutionCorrected`. -/
noncomputable def rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitutionCorrected.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.2.2.2 #6, for real exponents that are no even integers -/
def rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitutionRealExponents : CalculusRule where
  id := "integration.rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitutionRealExponents"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.int 2)))]
  independent := ["m", "b", "c", "p"]
  conditions := [.nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))]
  priority := 202224
  description := "Rubi 4.17.3.0 1.2.2.2 #6, for real exponents that are no even integers"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#6"

end OSR.Rubi
