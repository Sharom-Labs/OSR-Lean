module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.1.1: substitutions of a root off the branch cut, variants

The result has a factor such as `√(b x²)/x`, which is constant off the cut of the root.
-/

namespace OSR.Rubi.S1_2_1_1

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.1.1 #22, off the branch cut -/
def rule22_off_cut : CRule where
  id := "integration.release4173_1_2_1_1_r22_off_cut"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:22"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.app2 .root (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 4) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.ne (.var "c") (.int 0)]
  offCutComplex := [(.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]
  priority := 201487
  description := "Rubi 4.17.3.0 1.2.1.1 #22, off the branch cut"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#22"

/-- The heads of `rule22_off_cut`. -/
noncomputable def rule22_off_cut.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 1.2.1.1 #23, off the branch cut -/
def rule23_off_cut : CRule where
  id := "integration.release4173_1_2_1_1_r23_off_cut"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:23"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.app2 .root (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 3) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.ne (.var "c") (.int 0)]
  offCutComplex := [(.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]
  priority := 201488
  description := "Rubi 4.17.3.0 1.2.1.1 #23, off the branch cut"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#23"

/-- The heads of `rule23_off_cut`. -/
noncomputable def rule23_off_cut.heads : List OSR.HeadSem := []

/-- RUBI 1.2.1.1 #18, off the branch cut -/
def listRule18_off_cut : CRule where
  id := "integration.rubi_1_2_1_1_r18_off_cut"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:18"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.app2 .root (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.rat (.var "p"), .ne (.var "c") (.int 0)]
  offCutComplex := [(.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]
  priority := 201503
  description := "RUBI 1.2.1.1 #18, off the branch cut"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:18" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#18"

/-- The heads of `listRule18_off_cut`. -/
noncomputable def listRule18_off_cut.heads : List OSR.HeadSem := [OSR.Heads.denominator]

end OSR.Rubi.S1_2_1_1
