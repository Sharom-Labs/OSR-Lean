module

public import OSR.HeadSemantics
public import OSR.IntegrationNum1.Provenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.1: x over a root, variants

Rules with `y = x^(n/k)/D^(1/k)` in a form that RUBI doesn't print.
-/

namespace OSR.Rubi.S1_1_3_1

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.1 #39, off the branch cut -/
def rule34_off_cut : CRule where
  id := "integration.rubi_1_1_3_1_r39_off_cut"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:39"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"), .nint (.var "p"), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0)]
  priority := 200995
  description := "RUBI 1.1.3.1 #39, off the branch cut"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:39" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#39"
  offCutComplex := [(.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))]

/-- The heads of `rule34_off_cut`. -/
noncomputable def rule34_off_cut.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #39, for both signs of a -/
def rule34_both_signs : CRule where
  id := "integration.rubi_1_1_3_1_r39_both_signs"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:39"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"), .nint (.var "p"), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0)]
  priority := 200995
  description := "RUBI 1.1.3.1 #39, for both signs of a"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:39" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#39"

/-- The heads of `rule34_both_signs`. -/
noncomputable def rule34_both_signs.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_1_3_1
