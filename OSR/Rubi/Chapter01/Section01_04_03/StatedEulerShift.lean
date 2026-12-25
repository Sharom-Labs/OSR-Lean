module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.4.3: Euler's substitution with a linear term, where `y` is not constant

For `b² = 4 a c`, `y` is constant on one side of a point. Over ℝ that side is left out by `offCutReal`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #9, where y is not constant -/
def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionVaryingSubstitution : CalculusRule where
  id := "integration.rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionVaryingSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int 2))))) (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.var "e")) (.app2 .mul (.var "b") (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x"))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "n", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .or (.ne (.var "c") (.int 0)) (.ne (.var "b") (.int 0))]
  offCutReal := [(.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.var "e")) (.app2 .mul (.var "b") (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.int 2))]
  priority := 19006
  description := "RUBI 1.3.3 #9, where y is not constant"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:9" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#9"

/-- The heads of `rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionVaryingSubstitution`. -/
noncomputable def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionVaryingSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.3.3 #10, where y is not constant -/
def rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitutionVaryingSubstitution : CalculusRule where
  id := "integration.rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitutionVaryingSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.app2 .add (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.var "x"))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "n", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "c") (.int 0)]
  offCutReal := [(.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2))]
  priority := 19648
  description := "RUBI 1.3.3 #10, where y is not constant"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:10" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#10"

/-- The heads of `rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitutionVaryingSubstitution`. -/
noncomputable def rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitutionVaryingSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.3.3 #14, where y is not constant -/
def rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionVaryingSubstitution : CalculusRule where
  id := "integration.rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionVaryingSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.pow (.var "f") (.app2 .mul (.int 2) (.var "m"))) (.int (-1)))) (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int 2))))) (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)))) (.pow (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.var "e")) (.app2 .mul (.var "b") (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x"))) (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "n", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.int 0), .int (.app2 .mul (.int 2) (.var "m")), .or (.int (.var "m")) (.gt (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)), .ne (.var "f") (.int 0), .ne (.var "c") (.int 0)]
  offCutReal := [(.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.var "e")) (.app2 .mul (.var "b") (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.int 2))]
  priority := 19071
  description := "RUBI 1.3.3 #14, where y is not constant"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:14" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#14"

/-- The heads of `rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionVaryingSubstitution`. -/
noncomputable def rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionVaryingSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.3.3 #15, where y is not constant -/
def rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitutionVaryingSubstitution : CalculusRule where
  id := "integration.rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitutionVaryingSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.var "e")) (.pow (.var "f") (.app2 .mul (.int 2) (.var "m")))) (.int (-1)))) (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)))) (.pow (.pow (.app2 .add (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "c", "d", "e", "f", "g", "i", "n", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0), .int (.app2 .mul (.int 2) (.var "m")), .or (.int (.var "m")) (.gt (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)), .ne (.var "f") (.int 0), .ne (.var "c") (.int 0)]
  offCutReal := [(.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2))]
  priority := 19007
  description := "RUBI 1.3.3 #15, where y is not constant"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:15" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#15"

/-- The heads of `rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitutionVaryingSubstitution`. -/
noncomputable def rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitutionVaryingSubstitution.heads : List HeadSemantics := []

end OSR.Rubi
