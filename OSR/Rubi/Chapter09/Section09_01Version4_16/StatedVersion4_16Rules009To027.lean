module

public import OSR.Core.Calculus
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSplitRules
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 9.1List: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

/-- `Int[a (b + c x), x] := a (b + c x)^2/(2 c)`. -/
def rubi09_01Version4_16Rule009LinearClosedForm : CalculusRule where
  id := "integration.rubi09_01Version4_16Rule009LinearClosedForm"; legacyId := some s!"{rubiLocatorIntegrandSimplification}:9"
  shape := .antideriv; x := "x"
  body := Toolkit.productExpression (variableExpression "a") (Toolkit.sumExpression (variableExpression "b") (Toolkit.productExpression (variableExpression "c") Toolkit.variableX))
  result := Toolkit.productExpression (Toolkit.productExpression (variableExpression "a") (.pow (Toolkit.sumExpression (variableExpression "b") (Toolkit.productExpression (variableExpression "c") Toolkit.variableX)) (.int 2)))
    (reciprocalExpression (Toolkit.productExpression (.int 2) (variableExpression "c")))
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c"]; priority := 60
  description := "Antiderivative of a constant times a linear function"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{rubiLocatorIntegrandSimplification}:9" "9 Miscellaneous/9.1 Integrand simplification rules.m#9"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 9.1 #25 -/
def rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["u", "a", "b", "n", "m", "c", "d", "j", "p"]
  conditions := [.eq (.var "j") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "p") (.app2 .mul (.int (-1)) (.var "m")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.int 0) (.var "d"),
    .ne (.var "u") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 208099
  description := "RUBI 9.1 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:25" "9 Miscellaneous/9.1 Integrand simplification rules.m#25"

/-- RUBI 9.1 #26 -/
def rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))) (.app2 .mul (.int 2) (.var "p"))) (.pow (.pow (.var "c") (.var "p")) (.int (-1))))))]
  independent := ["u", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208100
  description := "RUBI 9.1 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:26" "9 Miscellaneous/9.1 Integrand simplification rules.m#26"

/-- RUBI 9.1 #27 -/
def rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["u", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208101
  description := "RUBI 9.1 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:27" "9 Miscellaneous/9.1 Integrand simplification rules.m#27"

end

end OSR.Rubi
