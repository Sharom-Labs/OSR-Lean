module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.2.3: substitutions of a root off the branch cut, variants

The result has a factor such as `√(b x²)/x`, which is constant off the cut of the root.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.3 #21, off the branch cut -/
def rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.var "x") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 4))))) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))]
  priority := 200491
  description := "RUBI 1.1.3.3 #21, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:21" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#21"

/-- The heads of `rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 1.1.3.3 #23, off the branch cut -/
def rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.int 2) (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1)))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.int 2)))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))]
  priority := 200493
  description := "RUBI 1.1.3.3 #23, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:23" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#23"

/-- The heads of `rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
