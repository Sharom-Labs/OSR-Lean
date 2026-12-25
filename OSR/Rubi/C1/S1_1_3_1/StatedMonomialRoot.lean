module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.1: substitution of a root of a monomial, variants

Rules with `y = (c x^q)^(1/q)` under other conditions than RUBI's.
-/

namespace OSR.Rubi.S1_1_3_1

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.3.1 #55, over the complex numbers -/
def rule55_small_exponent : CRule where
  id := "integration.release4173_1_1_3_1_r55_small_exponent"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:55"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))]
  substs := [("I1", (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.nint (.var "n"), .gt (.var "c") (.int 0), .ne (.var "q") (.int 0), .ge (.int 1) (.var "q"), .ge (.var "q") (.int (-1)), .ge (.int 1) (.app2 .mul (.var "n") (.var "q")), .ge (.app2 .mul (.var "n") (.var "q")) (.int (-1))]
  priority := 201012
  description := "Rubi 4.17.3.0 1.1.3.1 #55, over the complex numbers"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#55"

/-- RUBI 1.1.3.1 #51, over the complex numbers -/
def listRule51_small_exponent : CRule where
  id := "integration.rubi_1_1_3_1_r51_small_exponent"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:51"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))]
  substs := [("I1", (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.nint (.var "n"), .gt (.var "c") (.int 0), .ne (.var "q") (.int 0), .ge (.int 1) (.var "q"), .ge (.var "q") (.int (-1)), .ge (.int 1) (.app2 .mul (.var "n") (.var "q")), .ge (.app2 .mul (.var "n") (.var "q")) (.int (-1))]
  priority := 201023
  description := "RUBI 1.1.3.1 #51, over the complex numbers"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:51" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#51"

/-- Rubi 4.17.3.0 1.1.3.1 #54, over the complex numbers -/
def rule54_small_exponent : CRule where
  id := "integration.release4173_1_1_3_1_r54_small_exponent"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:54"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.rat (.var "n"), .nint (.var "n"), .gt (.var "c") (.int 0), .ne (.var "q") (.int 0), .ge (.int 1) (.var "q"), .ge (.var "q") (.int (-1))]
  priority := 201011
  description := "Rubi 4.17.3.0 1.1.3.1 #54, over the complex numbers"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#54"

/-- The heads of `rule54_small_exponent`. -/
noncomputable def rule54_small_exponent.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #65, over the complex numbers -/
def listRule65_small_exponent : CRule where
  id := "integration.rubi_1_1_3_1_r65_small_exponent"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:65"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.rat (.var "n"), .nint (.var "n"), .gt (.var "c") (.int 0), .ne (.var "q") (.int 0), .ge (.int 1) (.var "q"), .ge (.var "q") (.int (-1))]
  priority := 201025
  description := "RUBI 1.1.3.1 #65, over the complex numbers"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:65" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#65"

/-- The heads of `listRule65_small_exponent`. -/
noncomputable def listRule65_small_exponent.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- Rubi 4.17.3.0 1.1.3.1 #53, for a positive coefficient -/
def rule53_positive_coefficient : CRule where
  id := "integration.release4173_1_1_3_1_r53_positive_coefficient"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:53"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))]
  substs := [("I1", (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.var "q")), .gt (.var "c") (.int 0), .or (.nint (.var "q")) (.int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))), .ne (.var "q") (.int 0)]
  priority := 201010
  description := "Rubi 4.17.3.0 1.1.3.1 #53, for a positive coefficient"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#53"

/-- RUBI 1.1.3.1 #50, for a positive coefficient -/
def listRule50_positive_coefficient : CRule where
  id := "integration.rubi_1_1_3_1_r50_positive_coefficient"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:50"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))]
  substs := [("I1", (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.var "q")), .gt (.var "c") (.int 0), .or (.nint (.var "q")) (.int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))), .ne (.var "q") (.int 0)]
  priority := 201022
  description := "RUBI 1.1.3.1 #50, for a positive coefficient"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:50" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#50"

/-- Rubi 4.17.3.0 1.1.3.1 #55, for both signs of x -/
def rule55_both_signs : CRule where
  id := "integration.release4173_1_1_3_1_r55_both_signs"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:55"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app1 .abs (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "c")) (.var "n"))) (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))]
  substs := [("I1", (.app1 .abs (.var "x")))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.nint (.var "n")]
  priority := 201012
  description := "Rubi 4.17.3.0 1.1.3.1 #55, for both signs of x"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#55"

/-- The heads of `rule55_both_signs`. -/
noncomputable def rule55_both_signs.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #51, for both signs of x -/
def listRule51_both_signs : CRule where
  id := "integration.rubi_1_1_3_1_r51_both_signs"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:51"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app1 .abs (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "c")) (.var "n"))) (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))]
  substs := [("I1", (.app1 .abs (.var "x")))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.nint (.var "n")]
  priority := 201023
  description := "RUBI 1.1.3.1 #51, for both signs of x"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:51" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#51"

/-- The heads of `listRule51_both_signs`. -/
noncomputable def listRule51_both_signs.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 1.1.3.1 #54, for both signs of x -/
def rule54_both_signs : CRule where
  id := "integration.release4173_1_1_3_1_r54_both_signs"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:54"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app1 .abs (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "c")) (.var "n"))) (.pow (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.rat (.var "n"), .nint (.var "n")]
  priority := 201011
  description := "Rubi 4.17.3.0 1.1.3.1 #54, for both signs of x"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#54"

/-- The heads of `rule54_both_signs`. -/
noncomputable def rule54_both_signs.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #65, for both signs of x -/
def listRule65_both_signs : CRule where
  id := "integration.rubi_1_1_3_1_r65_both_signs"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:65"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app1 .abs (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "c")) (.var "n"))) (.pow (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.rat (.var "n"), .nint (.var "n")]
  priority := 201025
  description := "RUBI 1.1.3.1 #65, for both signs of x"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:65" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#65"

/-- The heads of `listRule65_both_signs`. -/
noncomputable def listRule65_both_signs.heads : List OSR.HeadSem := [OSR.Heads.denominator]

end OSR.Rubi.S1_1_3_1
