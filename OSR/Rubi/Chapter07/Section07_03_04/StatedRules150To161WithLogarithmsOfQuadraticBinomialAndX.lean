module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_03_04.Lemmas.HyperbolicArctangent
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 7.3.4, release cell 155. -/
def rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction : CalculusRule where
  id := "integration.rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:155"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.var "m")) (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.logarithmExpression (Toolkit.sumExpression (.var "f") (Toolkit.productExpression (.var "g") (Toolkit.powerExpression (.var "x") (.int (2))))))))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_04.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.sumExpression (.var "m") (.int (1)))) (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.logarithmExpression (Toolkit.sumExpression (.var "f") (Toolkit.productExpression (.var "g") (Toolkit.powerExpression (.var "x") (.int (2))))))))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_04.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "m") (.int (1))) (.int (-1)))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "e")) (.var "g")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "m") (.int (1))) (.int (-1)))) (.var "I1")))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "c")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "m") (.int (1))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.sumExpression (.var "m") (.int (2)))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_04.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "f") (Toolkit.productExpression (.var "g") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (-1))))), ("I2",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.sumExpression (.var "m") (.int (1)))) (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.logarithmExpression (Toolkit.sumExpression (.var "f") (Toolkit.productExpression (.var "g") (Toolkit.powerExpression (.var "x") (.int (2))))))))) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "c") (.int (2)))) (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 6735
  description := "Rubi 7.3.4 cell 155 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#155", license := some "MIT"}]}

/-- The heads `rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction` uses. -/
noncomputable def rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus

/-- Rubi 7.3.4, release cell 161. -/
def rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction : CalculusRule where
  id := "integration.rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:161"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (.var "x") (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.logarithmExpression (Toolkit.sumExpression (.var "f") (Toolkit.productExpression (.var "g") (Toolkit.powerExpression (.var "x") (.int (2))))))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_04.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.int (2))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.sumExpression (.var "f") (Toolkit.productExpression (.var "g") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.logarithmExpression (Toolkit.sumExpression (.var "f") (Toolkit.productExpression (.var "g") (Toolkit.powerExpression (.var "x") (.int (2))))))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_04.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.int (2)))) (Toolkit.powerExpression (Toolkit.productExpression (.int (2)) (.var "g")) (.int (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "e")) (Toolkit.powerExpression (.var "x") (.int (2)))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_04.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.int (2)))) (Toolkit.powerExpression (.int (2)) (.int (-1))))) (Toolkit.productExpression (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "c") (.int (-1)))) (.var "I1"))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.logarithmExpression (Toolkit.sumExpression (.var "f") (Toolkit.productExpression (.var "g") (Toolkit.powerExpression (.var "x") (.int (2)))))))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_04.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))))), ("I2",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.int (2))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_04.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "c") (.int (2)))) (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 6741
  description := "Rubi 7.3.4 cell 161 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#161", license := some "MIT"}]}

/-- The heads `rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction` uses. -/
noncomputable def rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.1 #164 -/
def rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01 : CalculusRule where
  id := "integration.rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:164"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 10003
  description := "RUBI 7.3.1 #164"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:164" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#164"

/-- The heads `rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01` uses. -/
noncomputable def rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #144 -/
def rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction : CalculusRule where
  id := "integration.rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:144"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 10111
  description := "RUBI 7.3.4 #144"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:144" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#144"

/-- The heads `rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction` uses. -/
noncomputable def rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #140 -/
def rubi07_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanhOverXExpansion : CalculusRule where
  id := "integration.rubi07_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanhOverXExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:140"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.var "e") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 10401
  description := "RUBI 7.3.4 #140"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:140" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#140"

/-- RUBI 7.3.4 #138 -/
def rubi07_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanhOverXExpansion : CalculusRule where
  id := "integration.rubi07_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanhOverXExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:138"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "f", "g"]
  priority := 10404
  description := "RUBI 7.3.4 #138"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:138" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#138"

/-- RUBI 7.3.1 #160 -/
def rubi07_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanhOverXExpansionCopyFrom07_03_01 : CalculusRule where
  id := "integration.rubi07_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanhOverXExpansionCopyFrom07_03_01"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:160"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.var "e") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 10409
  description := "RUBI 7.3.1 #160"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:160" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#160"

/-- RUBI 7.3.1 #158 -/
def rubi07_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanhOverXExpansionCopyFrom07_03_01 : CalculusRule where
  id := "integration.rubi07_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanhOverXExpansionCopyFrom07_03_01"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:158"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "f", "g"]
  priority := 10411
  description := "RUBI 7.3.1 #158"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:158" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#158"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #142 -/
def rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction : CalculusRule where
  id := "integration.rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:142"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "g")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 10901
  description := "RUBI 7.3.4 #142"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:142" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#142"

/-- The heads `rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction` uses. -/
noncomputable def rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.heads : List HeadSemantics := []

/-- RUBI 7.3.1 #162 -/
def rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01 : CalculusRule where
  id := "integration.rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:162"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "g")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 10902
  description := "RUBI 7.3.1 #162"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:162" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#162"

/-- The heads `rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01` uses. -/
noncomputable def rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.1 #159 -/
def rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01 : CalculusRule where
  id := "integration.rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:159"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.pow (.var "x") (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "f", "g"]
  priority := 15005
  description := "RUBI 7.3.1 #159"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:159" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#159"

/-- The heads `rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01` uses. -/
noncomputable def rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.heads : List HeadSemantics := []

/-- RUBI 7.3.1 #161 -/
def rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01 : CalculusRule where
  id := "integration.rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:161"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.var "e") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.var "x") (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 15006
  description := "RUBI 7.3.1 #161"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:161" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#161"

/-- The heads `rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01` uses. -/
noncomputable def rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #139 -/
def rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion : CalculusRule where
  id := "integration.rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:139"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.pow (.var "x") (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "f", "g"]
  priority := 15008
  description := "RUBI 7.3.4 #139"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:139" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#139"

/-- The heads `rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion` uses. -/
noncomputable def rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #141 -/
def rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion : CalculusRule where
  id := "integration.rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:141"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.var "e") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.var "x") (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 15009
  description := "RUBI 7.3.4 #141"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:141" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#141"

/-- The heads `rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion` uses. -/
noncomputable def rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.heads : List HeadSemantics := []

end

end OSR.Rubi
