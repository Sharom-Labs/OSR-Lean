module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.3.3: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #16 with absolute values: |x| and |a + b x^(s - r)| -/
def rubi01_03_03Rule021PowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_03_03Rule021PowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Fx" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))))]
  independent := ["a", "r", "b", "s", "p"]
  conditions := []
  priority := 203114
  description := "RUBI 1.3.3 #16, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:16" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#16"

/-- The heads of `rubi01_03_03Rule021PowerOfXPowerSumRewritingCorrected`. -/
noncomputable def rubi01_03_03Rule021PowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.3.3 #17 with absolute values: |x| and |a + b x^(s - r) + c x^(t - r)| -/
def rubi01_03_03Rule022PowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_03_03Rule022PowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Fx" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))))]
  independent := ["a", "r", "b", "s", "c", "t", "p"]
  conditions := []
  priority := 203115
  description := "RUBI 1.3.3 #17, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:17" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#17"

/-- The heads of `rubi01_03_03Rule022PowerOfXPowerSumRewritingCorrected`. -/
noncomputable def rubi01_03_03Rule022PowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.3.3 #18 with absolute values: |x| and |a + b x^(s - r) + c x^(t - r) + d x^(q - r)| -/
def rubi01_03_03Rule023PowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_03_03Rule023PowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Fx" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))))]
  independent := ["a", "r", "b", "s", "c", "t", "d", "q", "p"]
  conditions := []
  priority := 203116
  description := "RUBI 1.3.3 #18, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:18" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#18"

/-- The heads of `rubi01_03_03Rule023PowerOfXPowerSumRewritingCorrected`. -/
noncomputable def rubi01_03_03Rule023PowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
