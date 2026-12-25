module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 5.3.4, release cell 120. -/
def rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:120"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (.var "a") (.var "I1")) (Toolkit.productExpression (.var "b") (.var "I2")))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q")))), ("I2",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := []
  priority := 5609
  description := "Rubi 5.3.4 cell 120 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#120", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 145. -/
def rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:145"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.logarithmExpression (Toolkit.productExpression (.var "d") (Toolkit.powerExpression (.var "x") (.var "m")))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (Toolkit.powerExpression (.var "x") (.var "n"))) (.int (-1))))))) (Toolkit.powerExpression (.var "x") (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (.var "a") (.var "I1")) (Toolkit.productExpression (.var "b") (.var "I2")))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.logarithmExpression (Toolkit.productExpression (.var "d") (Toolkit.powerExpression (.var "x") (.var "m")))) (Toolkit.powerExpression (.var "x") (.int (-1))))), ("I2",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.logarithmExpression (Toolkit.productExpression (.var "d") (Toolkit.powerExpression (.var "x") (.var "m")))) (Toolkit.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (Toolkit.powerExpression (.var "x") (.var "n"))) (.int (-1))))) (Toolkit.powerExpression (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := []
  priority := 5634
  description := "Rubi 5.3.4 cell 145 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#145", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

abbrev Section05_03_04.arctangentExpression := Expr.app1 .arctan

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


/-- Rubi 5.3.4, release cell 14. -/
def rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:14"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q")) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "c")) (.var "q")) (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "q")) (.int (1)))) (.int (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "x") (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "q")) (.int (1))) (.int (-1))))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "d")) (.var "q")) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .gt (.var "q") (.int (0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5505
  description := "Rubi 5.3.4 cell 14 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#14", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.4, release cell 34. -/
def rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:34"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q")) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "b")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (4)) (.var "c")) (.var "d")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "x")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "d")) (Toolkit.sumExpression (.var "q") (.int (1)))) (.int (-1))))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "q")) (.int (3))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "d")) (Toolkit.sumExpression (.var "q") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1)))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .gt (.int (-1)) (.var "q"), .ne (.var "q") (Toolkit.productExpression (.int (-3)) (Toolkit.powerExpression (.int (2)) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5523
  description := "Rubi 5.3.4 cell 34 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#34", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.4, release cell 72. -/
def rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:72"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.int (2))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (4)) (Toolkit.powerExpression (.var "c") (.int (3)))) (.var "d")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "x") (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (Toolkit.powerExpression (.var "c") (.int (2)))) (.var "d")) (Toolkit.sumExpression (.var "q") (.int (1)))) (.int (-1))))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (Toolkit.powerExpression (.var "c") (.int (2)))) (.var "d")) (Toolkit.sumExpression (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1)))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .gt (.int (-1)) (.var "q"), .ne (.var "q") (Toolkit.productExpression (.int (-5)) (Toolkit.powerExpression (.int (2)) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5561
  description := "Rubi 5.3.4 cell 72 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#72", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.4 cell 147 from the 4.17.3.0 release. -/
def rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:147"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.var "I1")))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "f", "g", "a", "b", "c"]
  conditions := [.or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5636
  description := "Rubi 5.3.4 cell 147 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#147", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.4 cell 155 from the 4.17.3.0 release. -/
def rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:155"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5644
  description := "Rubi 5.3.4 cell 155 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#155", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus


/-- Rubi 5.3.4, release cell 16. -/
def rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:16"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "p")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (1)))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "c")) (.var "q")) (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "q")) (.int (1)))) (.int (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "x") (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "q")) (.int (1))) (.int (-1))))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "d")) (.var "q")) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.var "I1"))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "b") (.int (2))) (.var "d")) (.var "p")) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "q")) (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "q")) (.int (1)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (2)))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .gt (.var "q") (.int (0)), .gt (.var "p") (.int (1))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5507
  description := "Rubi 5.3.4 cell 16 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#16", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.4, release cell 90. -/
def rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:90"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "f") (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (1)))))) (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2)))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "f")) (.var "p")) (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "m")) (.int (-1)))) (.var "I1"))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "f") (.int (2))) (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "m")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (1)))))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (2))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .gt (.var "p") (.int (0)), .gt (.var "m") (.int (1))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5579
  description := "Rubi 5.3.4 cell 90 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#90", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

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

/-- Rubi 5.3.4 cell 161 from the 4.17.3.0 release. -/
def rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:161"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "f", "g", "a", "b", "c"]
  conditions := [.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5650
  description := "Rubi 5.3.4 cell 161 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#161", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus


abbrev Section05_03_04.sineExpression := Expr.app1 .sin

/-- Rubi 5.3.4 cell 43 from the 4.17.3.0 release. -/
def rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:43"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.var "q"))) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.pow (.app1 .sin (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "q") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "q")]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5532
  description := "Rubi 5.3.4 cell 43 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#43", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.heads : List HeadSemantics := []

/-- Rubi 5.3.4, release cell 76. -/
def rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:76"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "b")) (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (.var "m"))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "d")) (Toolkit.powerExpression (.var "m") (.int (2)))) (.int (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "f")) (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (1)))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1))))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "f") (.int (2))) (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (2))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .eq (Toolkit.sumExpression (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (2)) (.var "q"))) (.int (2))) (.int (0)), .gt (.int (-1)) (.var "q")]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5565
  description := "Rubi 5.3.4 cell 76 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#76", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.4, release cell 78. -/
def rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:78"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "b")) (.var "p")) (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (.var "m"))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (1)))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "d")) (Toolkit.powerExpression (.var "m") (.int (2)))) (.int (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "f")) (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (1)))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1))))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "b") (.int (2))) (.var "p")) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.powerExpression (.var "m") (.int (2))) (.int (-1)))) (.var "I1")))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "f") (.int (2))) (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "q"))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (2))))))), ("I2",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (.var "x")) (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (-1)) (.int (2))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.sumExpression (.var "q") (.int (1))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section05_03_04.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .eq (Toolkit.sumExpression (Toolkit.sumExpression (.var "m") (Toolkit.productExpression (.int (2)) (.var "q"))) (.int (2))) (.int (0)), .gt (.int (-1)) (.var "q"), .gt (.var "p") (.int (1))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5567
  description := "Rubi 5.3.4 cell 78 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#78", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads : List HeadSemantics := []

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
open OSR OSR.Calculus


abbrev Section05_03_04.cosineExpression := Expr.app1 .cos

/-- Rubi 5.3.4 cell 2 from the 4.17.3.0 release. -/
def rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["f", "m", "a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.var "e") (.int 0)]
  priority := 5493
  description := "Rubi 5.3.4 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#2", license := some "MIT"}]}

/-- Rubi 5.3.4 cell 4 from the 4.17.3.0 release. -/
def rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 2) (.app2 .mul (.int (-2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 5495
  description := "Rubi 5.3.4 cell 4 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#4", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.4 cell 6 from the 4.17.3.0 release. -/
def rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "d") (.var "f")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["f", "m", "a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 5497
  description := "Rubi 5.3.4 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#6", license := some "MIT"}]}

/-- Rubi 5.3.4 cell 41 from the 4.17.3.0 release. -/
def rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution : CalculusRule where
  id := "integration.rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:41"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "d") (.var "q")) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.pow (.app1 .cos (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "q") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .or (.int (.var "q")) (.gt (.var "d") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 5530
  description := "Rubi 5.3.4 cell 41 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#41", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- Integrate the release rule as printed under its source conditions. -/
def rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["f", "m", "a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.var "e") (.int 0)]
  priority := 5492
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#1", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:29"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2)))))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (2)))) (.app2 .add (.var "p") (.int (1)))) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.int (2)) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .gt (.var "p") (.int (0)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "p"]
  priority := 5518
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#29", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:37"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.app2 .add (.var "q") (.int (1)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "q")) (.int (3))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.int (4)) (.pow (.app2 .add (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .gt (.int (-1)) (.var "q"), .gt (.var "p") (.int (1)), .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int (2)) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  priority := 5526
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#37", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi05_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:39"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .gt (.int (-1)) (.var "q"), .gt (.int (-1)) (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 5528
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#39", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads : List HeadSemantics := []

def rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:53"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "f") (.int (2)))) (.pow (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.gt (.var "p") (.int (0)), .gt (.var "m") (.int (1)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  priority := 5542
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#53", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:63"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .gt (.int (-1)) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 5552
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#63", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads : List HeadSemantics := []

def rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:67"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .gt (.var "p") (.int (0)), .ne (.var "q") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  priority := 5556
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#67", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:71"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int (2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.pow (.var "c") (.int (3)))) (.var "d")) (.pow (.app2 .add (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.pow (.var "c") (.int (2)))) (.var "d")) (.app2 .add (.var "q") (.int (1)))) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.pow (.var "c") (.int (2)))) (.var "d")) (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .gt (.int (-1)) (.var "q"), .ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int (2)) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "q"]
  priority := 5560
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#71", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:77"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.pow (.var "m") (.int (2))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "q"))) (.int (2))) (.int (0)), .gt (.int (-1)) (.var "q"), .gt (.var "p") (.int (1)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  priority := 5566
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#77", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:79"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "q"))) (.int (2))) (.int (0)), .gt (.int (-1)) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 5568
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#79", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads : List HeadSemantics := []

def rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:81"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "q"))) (.int (3))) (.int (0)), .gt (.var "p") (.int (0)), .ne (.var "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  priority := 5570
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#81", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:83"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (2)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (2)))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int (2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .ne (.var "m") (.int (-2)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 5572
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#83", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction.heads : List HeadSemantics := []

def rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:89"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "p")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.pow (.var "c") (.int (2))) (.var "m")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .gt (.var "p") (.int (0)), .gt (.var "m") (.int (1)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 5578
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#89", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

def rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:111"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "c") (.int (2))) (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "q"]
  priority := 5600
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#111", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- Integrate the release rule as printed under its source conditions. -/
def rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:127"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "f", "g", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 5616
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#127", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction.heads : List HeadSemantics := []

def rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:160"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int (2))))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int (2))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int (2))))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int (2)))) (.pow (.app2 .mul (.int (2)) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int (2)))) (.pow (.int (2)) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int (2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int (2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "c") (.int (2))) (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "f")),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 5649
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#160", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:105"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "q"))) (.int (2)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1)))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .int (.var "m"), .gt (.int (-1)) (.var "q"), .gt (.int (-1)) (.var "p"), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "q"))) (.int (2))) (.int (0)),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 5594
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#105", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads : List HeadSemantics := []

end

section
open Calculus

/-- RUBI 5.3.4, source rule 21 (OSR legacy ID) -/
def rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))]
  priority := 105374
  description := "RUBI 5.3.4, source rule 21 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:21"
    "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#21" "4.16.1"

/-- The heads `rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.heads : List HeadSemantics := []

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

/-- RUBI 5.3.4 #1 -/
def rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["f", "m", "a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.var "e") (.int 0)]
  priority := 9621
  description := "RUBI 5.3.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:1" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#1"

/-- RUBI 5.3.4 #103 -/
def rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:103"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9622
  description := "RUBI 5.3.4 #103"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:103" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#103"

/-- The heads `rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #11 -/
def rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "q") (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9623
  description := "RUBI 5.3.4 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:11" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#11"

/-- The heads `rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #115 -/
def rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:115"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "f", "g", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9624
  description := "RUBI 5.3.4 #115"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:115" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#115"

/-- The heads `rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #15 -/
def rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "p") (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9625
  description := "RUBI 5.3.4 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:15" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#15"

/-- The heads `rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #23 -/
def rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9626
  description := "RUBI 5.3.4 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:23" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#23"

/-- The heads `rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #27 -/
def rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9627
  description := "RUBI 5.3.4 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:27" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#27"

/-- The heads `rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #3 -/
def rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 2) (.app2 .mul (.int (-2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9628
  description := "RUBI 5.3.4 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:3" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#3"

/-- The heads `rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #31 -/
def rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 4) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9629
  description := "RUBI 5.3.4 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:31" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#31"

/-- The heads `rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #33 -/
def rubi05_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "q"),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9630
  description := "RUBI 5.3.4 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:33" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#33"

/-- The heads `rubi05_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #45 -/
def rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9631
  description := "RUBI 5.3.4 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:45" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#45"

/-- RUBI 5.3.4 #47 -/
def rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9632
  description := "RUBI 5.3.4 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:47" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#47"

/-- The heads `rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #55 -/
def rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9633
  description := "RUBI 5.3.4 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:55" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#55"

/-- The heads `rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #59 -/
def rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9634
  description := "RUBI 5.3.4 #59"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:59" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#59"

/-- The heads `rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #61 -/
def rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9635
  description := "RUBI 5.3.4 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:61" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#61"

/-- The heads `rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #63 -/
def rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9701
  description := "RUBI 5.3.4 #63"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:63" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#63"

/-- The heads `rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #65 -/
def rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9702
  description := "RUBI 5.3.4 #65"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:65" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#65"

/-- The heads `rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #67 -/
def rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9703
  description := "RUBI 5.3.4 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:67" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#67"

/-- The heads `rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #69 -/
def rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "m") (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9704
  description := "RUBI 5.3.4 #69"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:69" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#69"

/-- The heads `rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #71 -/
def rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9705
  description := "RUBI 5.3.4 #71"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:71" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#71"

/-- The heads `rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #73 -/
def rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:73"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9706
  description := "RUBI 5.3.4 #73"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:73" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#73"

/-- The heads `rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #75 -/
def rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "m") (.int (-2)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9707
  description := "RUBI 5.3.4 #75"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:75" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#75"

/-- The heads `rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #81 -/
def rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "p")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9708
  description := "RUBI 5.3.4 #81"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:81" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#81"

/-- RUBI 5.3.4 #9 -/
def rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9709
  description := "RUBI 5.3.4 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:9" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#9"

/-- The heads `rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction.heads : List HeadSemantics := []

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

/-- RUBI 5.3.4 #97 -/
def rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:97"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.int (-1)) (.var "q"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9711
  description := "RUBI 5.3.4 #97"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:97" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#97"

/-- The heads `rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #41 -/
def rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  priority := 10402
  description := "RUBI 5.3.4 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:41" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#41"

/-- RUBI 5.3.4 #140 -/
def rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:140"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.var "e") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 10405
  description := "RUBI 5.3.4 #140"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:140" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#140"

/-- RUBI 5.3.4 #138 -/
def rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:138"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "f", "g"]
  priority := 10407
  description := "RUBI 5.3.4 #138"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:138" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#138"

/-- RUBI 5.3.4 #132 -/
def rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:132"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 10408
  description := "RUBI 5.3.4 #132"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:132" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#132"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #107 -/
def rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:107"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  priority := 10512
  description := "RUBI 5.3.4 #107"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:107" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#107"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #134 -/
def rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:134"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "g")) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "f", "g", "a", "b", "c"]
  conditions := [.or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 10803
  description := "RUBI 5.3.4 #134"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:134" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#134"

/-- The heads `rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #142 -/
def rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:142"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "g")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 10903
  description := "RUBI 5.3.4 #142"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:142" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#142"

/-- The heads `rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.heads : List HeadSemantics := []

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

/-- RUBI 5.3.4 #5 -/
def rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.var "f")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "m")]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 11603
  description := "RUBI 5.3.4 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#5"

/-- The heads `rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion.heads : List HeadSemantics := []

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

/-- RUBI 5.3.4 #144 -/
def rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:144"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 11898
  description := "RUBI 5.3.4 #144"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:144" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#144"

/-- The heads `rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #24 -/
def rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15601
  description := "RUBI 5.3.4 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:24" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#24"

/-- The heads `rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #60 -/
def rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15602
  description := "RUBI 5.3.4 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:60" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#60"

/-- The heads `rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #76 -/
def rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:76"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "m") (.int (-2)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15603
  description := "RUBI 5.3.4 #76"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:76" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#76"

/-- The heads `rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #46 -/
def rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15608
  description := "RUBI 5.3.4 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:46" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#46"

/-- The heads `rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #62 -/
def rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15609
  description := "RUBI 5.3.4 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:62" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#62"

/-- The heads `rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #16 -/
def rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "p") (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15614
  description := "RUBI 5.3.4 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:16" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#16"

/-- The heads `rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #34 -/
def rubi05_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "q"),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15615
  description := "RUBI 5.3.4 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:34" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#34"

/-- The heads `rubi05_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #56 -/
def rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15616
  description := "RUBI 5.3.4 #56"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:56" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#56"

/-- The heads `rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #66 -/
def rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15617
  description := "RUBI 5.3.4 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:66" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#66"

/-- The heads `rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #74 -/
def rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:74"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15618
  description := "RUBI 5.3.4 #74"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:74" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#74"

/-- The heads `rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #104 -/
def rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15619
  description := "RUBI 5.3.4 #104"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:104" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#104"

/-- The heads `rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #48 -/
def rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15622
  description := "RUBI 5.3.4 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:48" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#48"

/-- The heads `rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #72 -/
def rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:72"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15623
  description := "RUBI 5.3.4 #72"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:72" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#72"

/-- The heads `rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #125 -/
def rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm : CalculusRule where
  id := "integration.rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:125"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.int (-1))))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 4) (.var "a")) (.app2 .mul (.var "b") (.const .pi))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 4) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.const .pi))) (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15624
  description := "RUBI 5.3.4 #125"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:125" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#125"

/-- The heads `rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #42 -/
def rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  priority := 16006
  description := "RUBI 5.3.4 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:42" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#42"

/-- RUBI 5.3.4 #139 -/
def rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:139"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "f", "g"]
  priority := 16007
  description := "RUBI 5.3.4 #139"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:139" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#139"

/-- RUBI 5.3.4 #141 -/
def rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:141"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.var "e") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 16008
  description := "RUBI 5.3.4 #141"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:141" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#141"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #98 -/
def rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:98"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.int (-1)) (.var "q"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 17600
  description := "RUBI 5.3.4 #98"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:98" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#98"

/-- The heads `rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.4 #19 -/
def rubi05_03_04Rule025PowerOfLinearInArctanOverSqrtQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi05_03_04Rule025PowerOfLinearInArctanOverSqrtQuadraticBinomialSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sec (.var "x"))))]
  substs := [("I1", (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "d") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19603
  description := "RUBI 5.3.4 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:19" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#19"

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

/-- RUBI 5.3.4 #7 -/
def rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .or (.or (.gt (.var "q") (.int 0)) (.ne (.var "a") (.int 0))) (.int (.var "m"))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206183
  description := "RUBI 5.3.4 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:7" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#7"

/-- The heads `rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #8 -/
def rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .or (.or (.gt (.var "q") (.int 0)) (.ne (.var "a") (.int 0))) (.int (.var "m"))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206184
  description := "RUBI 5.3.4 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:8" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#8"

/-- The heads `rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #20 -/
def rubi05_03_04Rule026PowerOfLinearInArccotOverSqrtQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi05_03_04Rule026PowerOfLinearInArccotOverSqrtQuadraticBinomialSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .csc (.var "x"))))]
  substs := [("I1", (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206196
  description := "RUBI 5.3.4 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:20" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#20"

/-- The heads `rubi05_03_04Rule026PowerOfLinearInArccotOverSqrtQuadraticBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule026PowerOfLinearInArccotOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #25 -/
def rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206201
  description := "RUBI 5.3.4 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:25" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#25"

/-- The heads `rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #26 -/
def rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:26"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206202
  description := "RUBI 5.3.4 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:26" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#26"

/-- The heads `rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #29 -/
def rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206205
  description := "RUBI 5.3.4 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:29" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#29"

/-- The heads `rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #30 -/
def rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 1)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206206
  description := "RUBI 5.3.4 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:30" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#30"

/-- The heads `rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #32 -/
def rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 4) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206208
  description := "RUBI 5.3.4 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:32" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#32"

/-- The heads `rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #38 -/
def rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.var "x")) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.pow (.app1 .sin (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "q") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.app2 .add (.var "q") (.pow (.int 2) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206214
  description := "RUBI 5.3.4 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:38" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#38"

/-- The heads `rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #43 -/
def rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206221
  description := "RUBI 5.3.4 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:43" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#43"

/-- The heads `rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #44 -/
def rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206222
  description := "RUBI 5.3.4 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:44" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#44"

/-- The heads `rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #51 -/
def rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
    .ne (.var "p") (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206229
  description := "RUBI 5.3.4 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:51" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#51"

/-- The heads `rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #52 -/
def rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
    .ne (.var "p") (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206230
  description := "RUBI 5.3.4 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:52" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#52"

/-- The heads `rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #57 -/
def rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "d", "e"]
  conditions := [.int (.var "m"),
    .or (.ne (.var "m") (.int 1)) (.eq (.var "a") (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206235
  description := "RUBI 5.3.4 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:57" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#57"

/-- The heads `rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #58 -/
def rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "d", "e"]
  conditions := [.int (.var "m"),
    .or (.ne (.var "m") (.int 1)) (.eq (.var "a") (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206236
  description := "RUBI 5.3.4 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:58" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#58"

/-- The heads `rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #77 -/
def rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated : CalculusRule where
  id := "integration.rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:77"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 1),
    .or (.eq (.var "p") (.int 1)) (.int (.var "m"))]
  priority := 206255
  description := "RUBI 5.3.4 #77"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:77" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#77"

/-- RUBI 5.3.4 #78 -/
def rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated : CalculusRule where
  id := "integration.rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 1),
    .or (.eq (.var "p") (.int 1)) (.int (.var "m"))]
  priority := 206256
  description := "RUBI 5.3.4 #78"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:78" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#78"

/-- RUBI 5.3.4 #79 -/
def rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:79"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.pow (.var "f") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "q") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.rat (.var "m")) (.eq (.var "p") (.int 1)),
    .or (.rat (.var "m")) (.int (.var "q"))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206257
  description := "RUBI 5.3.4 #79"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:79" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#79"

/-- The heads `rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #80 -/
def rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:80"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.pow (.var "f") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "q") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.rat (.var "m")) (.eq (.var "p") (.int 1)),
    .or (.rat (.var "m")) (.int (.var "q"))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206258
  description := "RUBI 5.3.4 #80"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:80" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#80"

/-- The heads `rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads : List HeadSemantics := []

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

/-- RUBI 5.3.4 #99 -/
def rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution : CalculusRule where
  id := "integration.rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:99"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "d") (.var "q")) (.pow (.pow (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app1 .sin (.var "x")) (.var "m"))) (.pow (.pow (.app1 .cos (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "q") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .int (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)),
    .or (.int (.var "q")) (.gt (.var "d") (.int 0)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206277
  description := "RUBI 5.3.4 #99"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:99" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#99"

/-- The heads `rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #101 -/
def rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:101"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.var "q"))) (.pow (.pow (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app1 .cos (.var "x")) (.var "m"))) (.pow (.pow (.app1 .sin (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "q") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206279
  description := "RUBI 5.3.4 #101"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:101" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#101"

/-- The heads `rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #102 -/
def rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution : CalculusRule where
  id := "integration.rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:102"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.var "x")) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.pow (.var "c") (.var "m")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app1 .cos (.var "x")) (.var "m"))) (.pow (.pow (.app1 .sin (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "q") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .int (.app2 .add (.var "q") (.pow (.int 2) (.int (-1)))),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206280
  description := "RUBI 5.3.4 #102"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:102" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#102"

/-- The heads `rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #105 -/
def rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:105"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 206285
  description := "RUBI 5.3.4 #105"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:105" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#105"

/-- RUBI 5.3.4 #106 -/
def rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:106"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 206286
  description := "RUBI 5.3.4 #106"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:106" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#106"

/-- RUBI 5.3.4 #109 -/
def rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:109"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))))]
  independent := ["f", "g", "m", "a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.var "m") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206291
  description := "RUBI 5.3.4 #109"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:109" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#109"

/-- The heads `rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #110 -/
def rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:110"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))))]
  independent := ["f", "g", "m", "a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.var "m") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206292
  description := "RUBI 5.3.4 #110"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:110" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#110"

/-- The heads `rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #116 -/
def rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:116"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "f", "g", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206298
  description := "RUBI 5.3.4 #116"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:116" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#116"

/-- The heads `rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #126 -/
def rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:126"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.app2 .add (.var "q") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "q", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206308
  description := "RUBI 5.3.4 #126"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:126" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#126"

/-- The heads `rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #127 -/
def rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:127"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.app2 .add (.var "q") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "q", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206309
  description := "RUBI 5.3.4 #127"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:127" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#127"

/-- The heads `rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads : List HeadSemantics := []

end

end OSR.Rubi
