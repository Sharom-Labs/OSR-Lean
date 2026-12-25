module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.4.3: variants with absolute values

Over ℝ, |v| in a symbolic power or a logarithm has a value where v < 0.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.4.3 #105, with absolute values. -/
def rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected : CalculusRule where
  id := "integration.rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:105"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.pow (.app1 .abs (.var "x")) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "q")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p"))) (.pow (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .mul (.int (-1)) (.var "q"))) (.int (-1)))))]
  independent := ["e", "m", "c", "d", "n", "q", "a", "b", "nn", "p"]
  conditions := [.int (.var "q"),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n"))))]
  priority := 203288
  description := "RUBI 1.4.3 #105, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:105" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#105"

/-- The heads of `rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected`. -/
noncomputable def rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
