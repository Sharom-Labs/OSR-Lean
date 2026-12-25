module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.7.9: a quotient with a denominator x -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.9 #81, where x is not 0 -/
def rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero : CalculusRule where
  id := "integration.rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:81"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "x")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))))
  independent := ["a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 4110
  description := "RUBI 4.7.9 #81, where x is not 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:81" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#81"

/-- The heads `rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.heads : List HeadSemantics := []

end OSR.Rubi
