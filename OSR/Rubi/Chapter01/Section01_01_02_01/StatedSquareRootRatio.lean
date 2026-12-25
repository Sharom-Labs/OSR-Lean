module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.2.1: substitutions of a root off the branch cut, variants

The result has a factor such as `√(b x²)/x`, which is constant off the cut of the root.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.1 #32, off the branch cut -/
def rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))]
  priority := 200413
  description := "RUBI 1.1.3.1 #32, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:32" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#32"

/-- The heads of `rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #33, off the branch cut -/
def rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.int 3))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))]
  priority := 200414
  description := "RUBI 1.1.3.1 #33, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:33" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#33"

/-- The heads of `rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #34, off the branch cut -/
def rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.int 3))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))]
  priority := 200415
  description := "RUBI 1.1.3.1 #34, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:34" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#34"

/-- The heads of `rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 1.1.2.1 #31, off the branch cut -/
def rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 5) (.pow (.int 6) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))]
  priority := 200417
  description := "RUBI 1.1.2.1 #31, off the branch cut"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:31" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#31"

/-- The heads of `rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
