module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: a variant for ℝ, and a corrected rule

The logarithm in the result is taken of an absolute value, so that it has a real value wherever the integrand has
one. RUBI's rule #24 has a wrong exponent in the new integral. -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.4 #13 with the logarithm of an absolute value. -/
def rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReductionRealForm : CalculusRule where
  id := "integration.rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReductionRealForm"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.var "g") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "f", "g"]
  conditions := [.ne (.var "g") (.int 0)]
  priority := 203695
  description := "RUBI 3.4 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:13" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#13"

/-- The heads `rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReductionRealForm.heads : List HeadSemantics := []

/-- RUBI 3.4 #24 with the exponent `(m + 1)/n - 1` for `m + 1/n - 1`. -/
def rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected : CalculusRule where
  id := "integration.rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.app2 .mul (.var "s") (.pow (.var "n") (.int (-1))))))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "p")))))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "f", "g", "s", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))]
  priority := 203710
  description := "RUBI 3.4 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:24" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#24"

end

end OSR.Rubi
