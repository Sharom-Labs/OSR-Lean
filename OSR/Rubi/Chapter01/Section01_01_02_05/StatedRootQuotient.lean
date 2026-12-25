module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.2.5: the substitution of a quotient of square roots, off the branch cuts
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.5 #32, off the branch cuts -/
def rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.int 2))) (.pow (.var "c") (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.var "a") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))), (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1))))]
  priority := 19651
  description := "RUBI 1.1.3.5 #32, off the branch cuts"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:32" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#32"

/-- The heads of `rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 1.1.3.5 #33, off the branch cuts -/
def rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.int 2))) (.pow (.var "c") (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.var "a") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))), (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1))))]
  priority := 19398
  description := "RUBI 1.1.3.5 #33, off the branch cuts"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:33" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#33"

/-- The heads of `rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 1.1.3.5 #34, off the branch cuts -/
def rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.int 2))) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "a", "b", "e", "f"]
  conditions := [.ne (.var "a") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))), (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1))))]
  priority := 200613
  description := "RUBI 1.1.3.5 #34, off the branch cuts"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:34" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#34"

/-- The heads of `rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
