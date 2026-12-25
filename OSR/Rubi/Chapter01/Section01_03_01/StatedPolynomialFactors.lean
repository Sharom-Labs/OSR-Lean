module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.3.1: a polynomial without constant term, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.1 u #1 with absolute values: |x| and |b + c x + d x²| -/
def rubi01_03_01Rule001FunctionTimesPolynomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_03_01Rule001FunctionTimesPolynomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.var "p"))))]
  independent := ["b", "c", "d", "p"]
  conditions := []
  priority := 203057
  description := "RUBI 1.3.1 u #1, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:1" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#1"

/-- The heads of `rubi01_03_01Rule001FunctionTimesPolynomialPowerRewritingCorrected`. -/
noncomputable def rubi01_03_01Rule001FunctionTimesPolynomialPowerRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
