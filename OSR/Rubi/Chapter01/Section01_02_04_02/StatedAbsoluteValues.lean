module

public import OSR.Core.Calculus
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.4.2: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.4.2 #20 with absolute values: |x| and |a + b x^(n - q) + c x^(2 (n - q))| -/
def rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "q"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "q")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))))) (.var "p"))))]
  independent := ["m", "a", "q", "b", "n", "c", "r", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .nint (.var "p")]
  priority := 203027
  description := "RUBI 1.2.4.2 #20, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:20" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p.m#20"

/-- RUBI 1.2.4.2 #4 with absolute values: |x| and |a + b x^(n - q) + c x^(2 (n - q))| -/
def rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.int 2)) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "q")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "q")))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))))) (.int 2)) (.int (-1)))))]
  independent := ["m", "a", "q", "b", "n", "c", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))]
  priority := 203029
  description := "RUBI 1.2.4.2 #4, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p.m#4"

end OSR.Rubi
