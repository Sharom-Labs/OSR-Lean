module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.4.1: substitutions with symbolic exponents, variants

With |y| for y, a power of y has a value also for y < 0 (`_corrected`); over ℝ, y = x^2 needs no odd exponent (`_real_exponent`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #16, with absolute values -/
def rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0)]
  priority := 203195
  description := "RUBI 1.3.4 #16, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:16" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#16"

/-- The heads of `rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitutionCorrected`. -/
noncomputable def rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #19, with absolute values -/
def rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "d", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.var "d") (.int 0)]
  priority := 203198
  description := "RUBI 1.3.4 #19, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:19" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#19"

/-- The heads of `rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitutionCorrected`. -/
noncomputable def rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #22, with absolute values -/
def rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.pow (.var "d") (.app2 .mul (.int 2) (.var "n"))) (.int (-1)))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "d", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (-2)) (.var "n")), .or (.int (.app2 .mul (.int 2) (.var "n"))) (.gt (.var "d") (.int 0)), .ne (.var "d") (.int 0)]
  priority := 203201
  description := "RUBI 1.3.4 #22, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:22" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#22"

/-- The heads of `rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitutionCorrected`. -/
noncomputable def rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitutionCorrected.heads : List HeadSemantics := []

end OSR.Rubi
