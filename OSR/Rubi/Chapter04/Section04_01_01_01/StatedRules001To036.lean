module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
public import OSR.Toolkit.ExpressionAbbreviations

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.1.1.1, source ordinal 36. -/
def rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting : CalculusRule where
  id := "integration.rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:36"
  shape := .antiderivRec
  x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.int 2) (.int (-1))))) (.var "n")))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := []
  priority := 3229
  description := "Rubi 4.17.3.0 4.1.1.1 #36"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:36", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#36", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
open OSR OSR.Calculus Filter Topology




abbrev _root_.OSR.Toolkit.dTimesX := _root_.OSR.Toolkit.productExpression (_root_.OSR.Toolkit.variableExpression "d") (_root_.OSR.Toolkit.variableExpression "x")

def rubi04_01_01_01Rule005SinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule005SinClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:5"
  shape := .antideriv
  x := "x"
  body := _root_.OSR.Toolkit.sineExpression (_root_.OSR.Toolkit.sumExpression (_root_.OSR.Toolkit.sumExpression (_root_.OSR.Toolkit.variableExpression "c") (_root_.OSR.Toolkit.productExpression (.const .pi) (_root_.OSR.Toolkit.reciprocalExpression (_root_.OSR.Toolkit.integerExpression 2)))) _root_.OSR.Toolkit.dTimesX)
  result := _root_.OSR.Toolkit.productExpression (_root_.OSR.Toolkit.sineExpression (_root_.OSR.Toolkit.sumExpression (_root_.OSR.Toolkit.variableExpression "c") _root_.OSR.Toolkit.dTimesX)) (_root_.OSR.Toolkit.reciprocalExpression (_root_.OSR.Toolkit.variableExpression "d"))
  independent := ["c","d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 3201
  description := "Integrate sine with an affine phase shifted by a quarter turn."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.1.1.1, source ordinal 3. -/
def rubi04_01_01_01Rule003SinPowerReduction : CalculusRule where
  id := "integration.rubi04_01_01_01Rule003SinPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:3"
  shape := .antiderivRec
  x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["b", "c", "d", "n"]
  conditions := [(.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3199
  description := "Rubi 4.17.3.0 4.1.1.1 #3"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:3", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.1.1, source ordinal 4. -/
def rubi04_01_01_01Rule004SinPowerReduction : CalculusRule where
  id := "integration.rubi04_01_01_01Rule004SinPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:4"
  shape := .antiderivRec
  x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.int 2))))]
  independent := ["b", "c", "d", "n"]
  conditions := [(.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3200
  description := "Rubi 4.17.3.0 4.1.1.1 #4"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:4", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.1.1, source ordinal 10. -/
def rubi04_01_01_01Rule010SinPowerRewriting : CalculusRule where
  id := "integration.rubi04_01_01_01Rule010SinPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:10"
  shape := .antiderivRec
  x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")) (.pow (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))]
  independent := ["b", "c", "d", "n"]
  conditions := [(.gt (.var "n") (.int (-1))), (.gt (.int 1) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))]
  priority := 3205
  description := "Rubi 4.17.3.0 4.1.1.1 #10"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:10", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.1.1, source ordinal 19. -/
def rubi04_01_01_01Rule019PowerOfLinearInSinReduction : CalculusRule where
  id := "integration.rubi04_01_01_01Rule019PowerOfLinearInSinReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:19"
  shape := .antiderivRec
  x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3213
  description := "Rubi 4.17.3.0 4.1.1.1 #19"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:19", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#19", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.1.1, source ordinal 26. -/
def rubi04_01_01_01Rule026PowerOfLinearInSinReduction : CalculusRule where
  id := "integration.rubi04_01_01_01Rule026PowerOfLinearInSinReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:26"
  shape := .antiderivRec
  x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "n")) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3219
  description := "Rubi 4.17.3.0 4.1.1.1 #26"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:26", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#26", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.1.1.1, source ordinal 34. -/
def rubi04_01_01_01Rule034PowerOfLinearInSinReduction : CalculusRule where
  id := "integration.rubi04_01_01_01Rule034PowerOfLinearInSinReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:34"
  shape := .antiderivRec
  x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "n") (.int 2))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3227
  description := "Rubi 4.17.3.0 4.1.1.1 #34"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:34", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.1.1 #2 -/
def rubi04_01_01_01Rule002SinSquaredClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule002SinSquaredClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:2"
  shape := .antideriv; x := "x"
  body := (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 12805
  description := "RUBI 4.1.1.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:2" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#2"

/-- RUBI 4.1.1.1 #11 -/
def rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:11"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.var "x")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12806
  description := "RUBI 4.1.1.1 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:11" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#11"

/-- RUBI 4.1.1.1 #6 -/
def rubi04_01_01_01Rule006SinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule006SinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:6"
  shape := .antideriv; x := "x"
  body := (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 12896
  description := "RUBI 4.1.1.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:6" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#6"

/-- RUBI 4.1.1.1 #15 -/
def rubi04_01_01_01Rule017OneOverLinearInSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule017OneOverLinearInSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12897
  description := "RUBI 4.1.1.1 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:15" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#15"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.1.1 #13 -/
def rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:13"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  priority := 13038
  description := "RUBI 4.1.1.1 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:13" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#13"

/-- The heads `rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.1.1 #16 -/
def rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19359
  description := "RUBI 4.1.1.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:16" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#16"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.1 #1 -/
def rubi04_01_01_01Rule001SinPowerSubstitution : CalculusRule where
  id := "integration.rubi04_01_01_01Rule001SinPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))))]
  substs := [("I1", (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["c", "d", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203837
  description := "RUBI 4.1.1.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:1" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#1"

/-- RUBI 4.1.1.1 #14 -/
def rubi04_01_01_01Rule016PowerOfLinearInSinReduction : CalculusRule where
  id := "integration.rubi04_01_01_01Rule016PowerOfLinearInSinReduction"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203850
  description := "RUBI 4.1.1.1 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:14" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#14"

/-- RUBI 4.1.1.1 #30 -/
def rubi04_01_01_01Rule027OneOverLinearInSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule027OneOverLinearInSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:30"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2))) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203860
  description := "RUBI 4.1.1.1 #30"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:30" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#30"

/-- RUBI 4.1.1.1 #31 -/
def rubi04_01_01_01Rule028OneOverLinearInSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule028OneOverLinearInSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:31"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2))) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2)))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "a"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203861
  description := "RUBI 4.1.1.1 #31"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:31" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#31"

/-- RUBI 4.1.1.1 #28 -/
def rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:28"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "x"))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .nint (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  priority := 203868
  description := "RUBI 4.1.1.1 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:28" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#28"

/-- The heads `rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
