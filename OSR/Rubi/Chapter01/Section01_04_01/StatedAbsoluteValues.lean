module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.4.1: a locally constant factor of a nested power, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #1 with absolute values: |a + b x| -/
def rubi01_04_01Rule048FunctionTimesLinearPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule048FunctionTimesLinearPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "q"))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.var "p") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.var "p") (.var "q")))))]
  independent := ["c", "d", "a", "b", "q", "p"]
  conditions := []
  priority := 203176
  description := "RUBI 1.3.4 #1, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:1" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#1"

/-- The heads of `rubi01_04_01Rule048FunctionTimesLinearPowerRewritingCorrected`. -/
noncomputable def rubi01_04_01Rule048FunctionTimesLinearPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #2 with absolute values: |a + b x| -/
def rubi01_04_01Rule049FunctionTimesLinearPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule049FunctionTimesLinearPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "q"))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.var "q")))))]
  independent := ["c", "d", "a", "b", "n", "q", "p"]
  conditions := []
  priority := 203177
  description := "RUBI 1.3.4 #2, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:2" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#2"

/-- The heads of `rubi01_04_01Rule049FunctionTimesLinearPowerRewritingCorrected`. -/
noncomputable def rubi01_04_01Rule049FunctionTimesLinearPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #3 with absolute values: |a + b x^n| -/
def rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.var "p") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.var "p") (.var "q")))))]
  independent := ["c", "a", "b", "n", "q", "p"]
  conditions := []
  priority := 203178
  description := "RUBI 1.3.4 #3, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:3" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#3"

/-- The heads of `rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #4 with absolute values: |1 + b x^n/a| -/
def rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1)))))) (.app2 .mul (.var "p") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1)))))) (.app2 .mul (.var "p") (.var "q")))))]
  independent := ["c", "a", "b", "n", "q", "p"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 203179
  description := "RUBI 1.3.4 #4, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:4" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#4"

/-- The heads of `rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #13 with absolute values: |a + b x^n| and |c + d x^n| -/
def rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.var "p") (.var "q"))) (.pow (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.var "p") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.var "p") (.var "q")))) (.pow (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.var "p") (.var "r")))))]
  independent := ["e", "a", "b", "n", "q", "c", "d", "r", "p"]
  conditions := []
  priority := 203192
  description := "RUBI 1.3.4 #13, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:13" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#13"

/-- The heads of `rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCorrected`. -/
noncomputable def rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #23 with absolute values: |a + b x^n| and |c + d x^n| -/
def rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "s"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "s"))) (.var "q"))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.var "q") (.var "s")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.var "q") (.var "s")))))]
  independent := ["e", "a", "b", "n", "r", "p", "f", "c", "d", "s", "q"]
  conditions := []
  priority := 203202
  description := "RUBI 1.3.4 #23, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:23" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#23"

/-- The heads of `rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCorrected`. -/
noncomputable def rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
