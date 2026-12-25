module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.1.2: a root of a product with a power of x, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.1.2 #77 with absolute values: |x| and |b + c x| -/
def rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingCorrected"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:77"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.var "x")) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.var "x")) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "m", "b", "c"]
  conditions := []
  priority := 201576
  description := "Rubi 4.17.3.0 1.2.1.2 #77, with absolute values"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#77"

/-- The heads of `rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingCorrected`. -/
noncomputable def rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.1.2 #88 with absolute values: |x| and |b + c x| -/
def rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:88"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.var "x")) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.var "x")) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "m", "b", "c"]
  conditions := []
  priority := 201665
  description := "RUBI 1.2.1.2 #88, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:88" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#88"

/-- The heads of `rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingCorrected`. -/
noncomputable def rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
