module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.4.1: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.4.1 #12 with absolute values: |x| and |a + b x^(n - j)| -/
def rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "j") (.var "p")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "j") (.fn "k" (.args [(.var "p")])))))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "j") (.var "p"))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))))))) (.var "p"))))]
  independent := ["a", "j", "b", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")]
  priority := 201427
  description := "RUBI 1.1.4.1 #12, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:12" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p.m#12"

/-- The heads of `rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrected`. -/
noncomputable def rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
