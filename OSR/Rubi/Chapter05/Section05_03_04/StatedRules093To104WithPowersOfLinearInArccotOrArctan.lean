module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter05.Section05_03_04.Lemmas.Arctangent
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 5.3.4, release cell 102. -/
def rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:102"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "e") (.int (-1)))) (.var "I1")) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (.var "d") (Toolkit.powerExpression (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (2))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (2))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .int (.var "p"), .int (Toolkit.productExpression (.int (2)) (.var "q")), .gt (.int (-1)) (.var "q"), .int (.var "m"), .gt (.var "m") (.int (1)), .ne (.var "p") (.int (-1))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5591
  description := "Rubi 5.3.4 cell 102 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#102", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads : List HeadSemantics := []

/-- Rubi 5.3.4, release cell 104. -/
def rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:104"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "d") (.int (-1)))) (.var "I1")) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "d") (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.sumExpression (.var "m") (.int (2)))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .int (.var "p"), .int (Toolkit.productExpression (.int (2)) (.var "q")), .gt (.int (-1)) (.var "q"), .int (.var "m"), .gt (.int (0)) (.var "m"), .ne (.var "p") (.int (-1))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5593
  description := "Rubi 5.3.4 cell 104 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#104", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus

/-- Rubi 5.3.4, release cell 98. -/
def rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:98"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.int (2))) (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2)))) (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2)))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (Toolkit.powerExpression (Toolkit.productExpression (.var "d") (.var "x")) (.int (-1)))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "c")) (.var "p")) (.var "I1"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.productExpression (.var "x") (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .gt (.var "p") (.int (0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5587
  description := "Rubi 5.3.4 cell 98 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#98", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus

/-- Rubi 5.3.4, release cell 100. -/
def rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:100"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (Toolkit.sumExpression (.var "m") (.int (1)))) (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2)))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "d") (.var "f")) (Toolkit.sumExpression (.var "m") (.int (1)))) (.int (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "c")) (.var "p")) (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (Toolkit.sumExpression (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (Toolkit.sumExpression (.var "m") (.int (2)))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "f") (.int (2))) (Toolkit.sumExpression (.var "m") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (Toolkit.sumExpression (.var "m") (.int (1)))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (1)))))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (Toolkit.sumExpression (.var "m") (.int (2)))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .gt (.var "p") (.int (0)), .gt (.int (-1)) (.var "m"), .ne (.var "m") (.int (-2))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5589
  description := "Rubi 5.3.4 cell 100 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#100", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

end

section
open Calculus

/-- RUBI 5.3.4, source rule 87 (OSR legacy ID) -/
def rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:87"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))]
  priority := 105442
  description := "RUBI 5.3.4, source rule 87 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:87"
    "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#87" "4.16.1"

/-- The heads `rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #93 -/
def rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:93"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "p"),
    .int (.app2 .mul (.int 2) (.var "q")),
    .gt (.int (-1)) (.var "q"),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "p") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9710
  description := "RUBI 5.3.4 #93"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:93" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#93"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #89 -/
def rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 11203
  description := "RUBI 5.3.4 #89"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:89" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#89"

/-- The heads `rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #91 -/
def rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:91"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "m") (.int (-2))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 11303
  description := "RUBI 5.3.4 #91"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:91" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#91"

/-- The heads `rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #95 -/
def rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:95"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "p"),
    .int (.app2 .mul (.int 2) (.var "q")),
    .gt (.int (-1)) (.var "q"),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .ne (.var "p") (.int (-1))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 11703
  description := "RUBI 5.3.4 #95"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:95" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#95"

/-- The heads `rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #85 -/
def rubi05_03_04Rule093PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi05_03_04Rule093PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:85"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.var "d") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .csc (.var "x"))))]
  substs := [("I1", (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "d") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19665
  description := "RUBI 5.3.4 #85"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:85" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#85"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 5.3.4 #86 -/
def rubi05_03_04Rule094PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi05_03_04Rule094PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:86"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sec (.var "x"))))]
  substs := [("I1", (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206264
  description := "RUBI 5.3.4 #86"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:86" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#86"

/-- The heads `rubi05_03_04Rule094PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule094PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
