module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.8: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open Calculus

/-- RUBI 1.2.2.8, Toolkit.Statements.Helpers.integrationBounds_source rule 3 (OSR legacy ID). -/
def rubi01_02_02_08Rule003LinearPowerOverSqrtQuarticTrinomialReduction : CalculusRule where
  id := "integration.rubi01_02_02_08Rule003LinearPowerOverSqrtQuarticTrinomialReduction"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:3"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "d") (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.variableExpression "x"))) (Toolkit.variableExpression "q")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b")
    (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2)))) (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 4)))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 3)) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "d") (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.variableExpression "x"))) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression
    1)))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2)))) (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 4)))) (Toolkit.integerExpression
    2))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1)) (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 4))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.powerExpression (Toolkit.variableExpression
    "d") (Toolkit.integerExpression 2))) (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 2)))) (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 4))))) (Toolkit.integerExpression (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression
    (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1)) (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 4))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression
    2))) (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 2)))) (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 4))))) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "d") (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.variableExpression "x"))) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1))) (Toolkit.powerExpression
    (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2)))) (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 4)))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression
    (-1)))) (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1))) (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 2))) (Toolkit.productExpression
    (Toolkit.variableExpression "b") (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 2))))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "e")) (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression
    2))) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 2))) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 2))))) (Toolkit.variableExpression "x"))) (Toolkit.productExpression
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "d")) (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 2))) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1))) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2)))) (Toolkit.productExpression (Toolkit.productExpression
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "c")) (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 3))) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 3))) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 3))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 4))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 4)))) (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)]
  priority := 102296
  description := "RUBI 1.2.2.8, source rule 3 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:3"
    "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m#3" "4.16.1"

/-- RUBI 1.2.2.8, Toolkit.Statements.Helpers.integrationBounds_source rule 4 (OSR legacy ID). -/
def rubi01_02_02_08Rule004LinearPowerOverSqrtQuarticBinomialReduction : CalculusRule where
  id := "integration.rubi01_02_02_08Rule004LinearPowerOverSqrtQuarticBinomialReduction"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:4"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "d") (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.variableExpression "x"))) (Toolkit.variableExpression "q")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression
    "x") (Toolkit.integerExpression 4)))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 3)) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "d") (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.variableExpression "x"))) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression
    1)))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 4)))) (Toolkit.integerExpression 2))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1)) (Toolkit.sumExpression
    (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 4))) (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 4))))) (Toolkit.integerExpression (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression
    (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1)) (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 4))) (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 4))))) (Toolkit.integerExpression
    (-1)))) (Toolkit.variableExpression "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "d") (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.variableExpression "x"))) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1))) (Toolkit.powerExpression
    (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 4)))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1)))) (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "d")
    (Toolkit.integerExpression 3)) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 2))) (Toolkit.variableExpression "e")) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression
    1))) (Toolkit.variableExpression "x"))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 2))) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 1))) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2)))) (Toolkit.productExpression
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "e") (Toolkit.integerExpression 3))) (Toolkit.sumExpression (Toolkit.variableExpression "q") (Toolkit.integerExpression 3))) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 3))))))]
  independent := ["a", "c", "d", "e", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 4))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 4)))) (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)]
  priority := 102297
  description := "RUBI 1.2.2.8, source rule 4 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:4"
    "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m#4" "4.16.1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.2.8 #1 -/
def rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  excluded := [(.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x")))]
  priority := 11897
  description := "RUBI 1.2.2.8 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m#1"

/-- The heads `rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.2.2.8 #2 -/
def rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "c", "d", "e"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  excluded := [(.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x")))]
  priority := 11898
  description := "RUBI 1.2.2.8 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m#2"

/-- The heads `rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.2.8 #11 -/
def rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution : CalculusRule where
  id := "integration.rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:11"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "A") (.int 2))) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e")))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.pow (.var "A") (.int 3))) (.var "B")) (.var "d")) (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "A") (.int 4))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 6))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 4))) (.app2 .add (.app2 .mul (.app2 .mul (.int 13) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .mul (.var "b") (.pow (.var "e") (.int 2)))))) (.int 0), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "e") (.int 4))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 12)) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "e") (.int 2)))))) (.int 0), .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.var "c")) (.var "d")) (.var "e")) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "e") (.int 2)))))) (.int 0), .ne (.var "A") (.int 0), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "c") (.int 0)]
  priority := 19084
  description := "RUBI 1.2.2.8 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m#11"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.8 #5 -/
def rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion : CalculusRule where
  id := "integration.rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x")))]
  priority := 202667
  description := "RUBI 1.2.2.8 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m#5"

/-- The heads `rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.heads : List HeadSemantics := []

/-- RUBI 1.2.2.8 #6 -/
def rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion : CalculusRule where
  id := "integration.rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "p", "d", "e"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x")))]
  priority := 202668
  description := "RUBI 1.2.2.8 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:6" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m#6"

/-- The heads `rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.heads : List HeadSemantics := []

end

end OSR.Rubi
