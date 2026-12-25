module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.4.1: variants with absolute values

Over ℝ, |v| in a symbolic power or a logarithm has a value where v < 0.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.4.1 #70, with absolute values. -/
def rubi01_04_01Rule008FunctionTimesLinearPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule008FunctionTimesLinearPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "n", "p"]
  conditions := []
  priority := 203142
  description := "RUBI 1.4.1 #70, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:70" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#70"

/-- The heads of `rubi01_04_01Rule008FunctionTimesLinearPowerRewritingCorrected`. -/
noncomputable def rubi01_04_01Rule008FunctionTimesLinearPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #123, with absolute values. -/
def rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:123"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "n")) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "n")) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "n", "p"]
  conditions := []
  priority := 203205
  description := "RUBI 1.4.1 #123, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:123" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#123"

/-- The heads of `rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
