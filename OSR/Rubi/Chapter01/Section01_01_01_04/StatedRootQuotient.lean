module

public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules017To036WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules025To042WithPowersOfLinear

@[expose] public section

/-!
# Rubi section 1.1.1.4: the substitution of a quotient of square roots, off the branch cuts
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit OSR.Rubi.Stated.Common

/-- RUBI 1.1.1.4 #25, off the branch cuts -/
def rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "h") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))]
  priority := 19397
  description := "RUBI 1.1.1.4 #25, off the branch cuts"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:25" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#25"

/-- The heads of `rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 1.1.1.4 #30, off the branch cuts -/
def rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))]
  priority := 19075
  description := "RUBI 1.1.1.4 #30, off the branch cuts"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:30" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#30"

/-- The heads of `rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 1.1.1.4 #36, off the branch cuts -/
def rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "a", "b", "e", "f", "g", "h"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))]
  priority := 200341
  description := "RUBI 1.1.1.4 #36, off the branch cuts"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:36" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#36"

/-- The heads of `rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.1.1.4 #25, off the two quotient-radicand branch cuts over ℂ. -/
def rubi01_01_01_04Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_01_04Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitution with
    id := "integration.rubi01_01_01_04Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts"
    conditions := rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts.conditions
    offCutComplex := rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts.offCutComplex }

/-- The heads of `rubi01_01_01_04Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_01_04Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads

/-- Rubi 4.17.3.0 1.1.1.4 #31, off the two quotient-radicand branch cuts over ℂ. -/
def rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution with
    id := "integration.rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts"
    conditions := rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts.conditions
    offCutComplex := rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts.offCutComplex }

/-- The heads of `rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads

/-- Rubi 4.17.3.0 1.1.1.4 #38, off the two quotient-radicand branch cuts over ℂ. -/
def rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution with
    id := "integration.rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts"
    conditions := rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts.conditions
    offCutComplex := rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts.offCutComplex }

/-- The heads of `rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads

/-- Rubi 4.17.3.0 1.1.1.4 #38, with both quotient radicands positive over ℝ. -/
def rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution with
    id := "integration.rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionNondegenerate"
    conditions := rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution.conditions }

/-- The heads of `rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionNondegenerate`. -/
noncomputable def rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionNondegenerate.heads : List HeadSemantics := rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution.heads

end OSR.Rubi
