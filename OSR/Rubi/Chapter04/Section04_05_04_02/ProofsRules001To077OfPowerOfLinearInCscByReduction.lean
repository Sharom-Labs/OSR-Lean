module

public import OSR.Rubi.Chapter04.Section04_05_04_02.StatedRules001To044
public import OSR.Toolkit.IntegerExponents
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Secant
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section04_05_04_02.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def rubi04_05_01_01Rule002CscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))))]
  conditions := [.gt (.var "n") (.int (1)), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["b", "c", "d", "n"]
  priority := 4345
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_01Rule003CscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_1_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int (1))) (.pow (.app2 .mul (.pow (.var "b") (.int (2))) (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.int (2)))))]
  conditions := [.gt (.int (-1)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["b", "c", "d", "n"]
  priority := 4346
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_1_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (2)))), ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (2))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d"]
  priority := 4353
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "e", "f", "m"]
  priority := 4373
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m")]
  independent := ["a", "b", "e", "f", "m"]
  priority := 4374
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r13"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:13"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (3))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m")]
  independent := ["a", "b", "e", "f", "m"]
  priority := 4376
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#13", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r17"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "d")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "n") (.int (1)), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "d", "e", "f", "n"]
  priority := 4380
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:24"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .eq (.app2 .add (.var "m") (.var "n")) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4387
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r25"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:25"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m")]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4388
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#25", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r27"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2)))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "n"))) (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "m") (.int (1)), .or (.gt (.int (-1)) (.var "n")) (.eq (.var "m") (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))), .or (.gt (.int (-1)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1))))), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4390
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:28"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2)))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "n"))) (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.int (3)) (.var "m")) (.app2 .mul (.int (2)) (.var "n"))) (.app2 .mul (.int (-1)) (.int (4))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "m") (.int (1)), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4391
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r29"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:29"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.var "n"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (1)), .gt (.int (2)) (.var "n"), .or (.int (.app2 .mul (.int (2)) (.var "m"))) (.int (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.int (.var "m"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4392
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#29", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r30"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:30"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2)))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (2)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (2)), .or (.int (.app2 .mul (.int (2)) (.var "m"))) (.int (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.int (.var "m"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4393
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#30", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .or (.int (.app2 .mul (.int (2)) (.var "m"))) (.int (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.int (.var "m"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4394
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.pow (.app2 .mul (.var "a") (.var "b")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "n") (.int (1))]
  independent := ["a", "b", "d", "e", "f", "n"]
  priority := 4395
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r33"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:33"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "a") (.int (2))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (0)) (.var "n")]
  independent := ["a", "b", "d", "e", "f", "n"]
  priority := 4396
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#33", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "a") (.var "b")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "d", "e", "f", "n"]
  priority := 4397
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r44"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:44"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "m") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "m") (.int (1)), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "e", "f", "m"]
  priority := 4407
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#44", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r48"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:48"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.int (2)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "e", "f", "m"]
  priority := 4410
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#48", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r58"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:58"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (0)), .gt (.int (1)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4420
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#58", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r59"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:59"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int (2)))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (1)), .gt (.int (2)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4421
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#59", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r62"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:62"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "m") (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (2)))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4424
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#62", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r70"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:70"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (3))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "a") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "n") (.int (1)), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "d", "e", "f", "n"]
  priority := 4432
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#70", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_2_r77"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:77"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "d", "e", "f"]
  priority := 4439
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#77", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_4_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.pow (.var "e") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.int (2)))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (2)))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  conditions := [.gt (.int (-1)) (.var "m")]
  independent := ["a", "b", "c", "d", "e", "m"]
  priority := 4460
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_4_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int (2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int (2)))), ("I2", (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int (2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e"]
  priority := 4468
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_4_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:14"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int (2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int (2))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e"]
  priority := 4470
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_2_1_r17"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "a") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 4497
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_2_1_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m:18"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))), ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 4498
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_2_1_r23"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m:23"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))), ("I2", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .or (.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))) (.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 4503
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#23", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_2_1_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))))), ("I2", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 4511
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_2_1_r37"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m:37"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 4516
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#37", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_2_2_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "c")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 4535
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_2_2_r23"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m:23"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .or (.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))) (.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 4550
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#23", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_2_2_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m:28"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "d") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 4555
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int (1))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m")]
  independent := ["A", "B", "a", "b", "e", "f", "m"]
  priority := 4578
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r13"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:13"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")) (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m")]
  independent := ["A", "B", "a", "b", "e", "f", "m"]
  priority := 4586
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#13", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule016PowerOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:16"
  x := "x"
  shape := .antideriv
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1))))
  integrals := []
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "n"))) (.int (0))]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4589
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r17"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))) (.int (0)), .ge (.int (-1)) (.var "m")]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4590
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r19"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:19"
  x := "x"
  shape := .antideriv
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1))))
  integrals := []
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "B")) (.var "n"))) (.int (0))]
  independent := ["A", "B", "a", "b", "d", "e", "f", "n"]
  priority := 4592
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#19", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:20"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "B")) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "d")) (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "B")) (.var "n"))) (.int (0)), .gt (.int (0)) (.var "n")]
  independent := ["A", "B", "a", "b", "d", "e", "f", "n"]
  priority := 4593
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r21"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:21"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "B")) (.var "n"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "B")) (.var "n"))) (.int (0)), .ge (.var "n") (.int (0))]
  independent := ["A", "B", "a", "b", "d", "e", "f", "n"]
  priority := 4594
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#21", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule024PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:24"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.var "d")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "b")) (.var "d")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n"))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m"), .gt (.var "n") (.int (0))]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4597
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r25"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:25"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "n")) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m"), .ge (.int (0)) (.var "n")]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4598
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#25", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:28"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4601
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionCopySecond : CalculusRule where
  id := "integration.release4173_4_5_3_1_r37"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:37"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int (1)))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "m") (.int (0)), .gt (.int (1)) (.var "m"), .ge (.int (-1)) (.var "n")]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4610
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#37", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_03_01Rule040LinearInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansionCopy : CalculusRule where
  id := "integration.release4173_4_5_3_1_r40"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:40"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["A", "B", "a", "b", "d", "e", "f"]
  priority := 4613
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#40", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_4_1_r17"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "m"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .gt (.app2 .mul (.int (2)) (.var "m")) (.int (0))]
  independent := ["A", "C", "a", "b", "e", "f", "m"]
  priority := 4635
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_4_2_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.var "a") (.var "C")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "A")) (.var "b")) (.app2 .add (.var "m") (.int (1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "m") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.gt (.int (-1)) (.var "m"), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["A", "B", "C", "a", "b", "e", "f", "m"]
  priority := 4656
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_4_2_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "A") (.var "C"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "A")) (.var "b")) (.app2 .add (.var "m") (.int (1))))) (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.gt (.int (-1)) (.var "m"), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["A", "C", "a", "b", "e", "f", "m"]
  priority := 4657
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_4_2_r13"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m:13"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.var "a") (.var "C")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "n")) (.int (1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m")]
  independent := ["A", "B", "C", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4662
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#13", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_4_2_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m:14"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.var "A") (.var "C"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "n")) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m")]
  independent := ["A", "C", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4663
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansionCopyFirst : CalculusRule where
  id := "integration.release4173_4_5_4_2_r35"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m:35"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C"))) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "d") (.int (2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "a") (.int (2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["A", "B", "C", "a", "b", "d", "e", "f"]
  priority := 4684
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansionCopyFirst : CalculusRule where
  id := "integration.release4173_4_5_4_2_r36"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m:36"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C"))) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "d") (.int (2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "a") (.int (2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["A", "C", "a", "b", "d", "e", "f"]
  priority := 4685
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#36", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansionCopyFirst : CalculusRule where
  id := "integration.release4173_4_5_4_2_r37"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m:37"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int (2))) (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["A", "B", "C", "a", "b", "d", "e", "f"]
  priority := 4686
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#37", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansionCopyFirst : CalculusRule where
  id := "integration.release4173_4_5_4_2_r38"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m:38"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int (2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.var "A") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["A", "C", "a", "b", "d", "e", "f"]
  priority := 4687
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#38", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_01_01Rule002TanPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_1_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.int (2)))))]
  conditions := [.gt (.int (-1)) (.var "n")]
  independent := ["b", "c", "d", "n"]
  priority := 4045
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_1_2_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .mul (.var "m") (.pow (.var "d") (.int (2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4068
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_1_2_r13"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m:13"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "n"))) (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .gt (.var "n") (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 4069
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#13", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_2_1_r48"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:48"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (2)))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int (2)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "m") (.var "n"))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2)))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (1)), .gt (.int (2)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 4140
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#48", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_2_1_r52"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:52"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.var "x")) (.pow (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2))))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2)))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 4144
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#52", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansionCopy : CalculusRule where
  id := "integration.release4173_4_3_3_1_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "ImaginaryI") (.var "B"))) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "B"))) (.pow (.int (2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.int (1)) (.app2 .mul (.var "ImaginaryI") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .ne (.app2 .add (.pow (.var "A") (.int (2))) (.pow (.var "B") (.int (2)))) (.int (0))]
  independent := ["A", "B", "ImaginaryI", "a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 4189
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_4_1_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.var "x")) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C"))) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), ("I2", (.app2 .mul (.app2 .add (.int (1)) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.int (0))]
  independent := ["A", "B", "C", "a", "b", "e", "f"]
  priority := 4199
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_4_1_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C")))) (.var "x")) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C")))) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C")) (.app2 .mul (.var "A") (.pow (.var "b") (.int (2))))) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), ("I2", (.app2 .mul (.app2 .add (.int (1)) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C")) (.app2 .mul (.var "A") (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .ne (.var "A") (.var "C")]
  independent := ["A", "C", "a", "b", "e", "f"]
  priority := 4200
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_04_02Rule014TwoPowersOfLinearInTanTimesQuadraticInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_4_2_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m:14"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.app2 .add (.var "n") (.int (1)))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int (1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C"))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d")))))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int (2))) (.var "m")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2)))) (.app2 .add (.var "n") (.int (1)))))))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2)))) (.int (0)), .gt (.var "m") (.int (0)), .gt (.int (-1)) (.var "n")]
  independent := ["A", "B", "C", "a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 4218
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_4_2_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m:20"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C"))) (.app2 .mul (.var "B") (.var "d")))) (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d"))) (.app2 .mul (.var "C") (.var "d"))))) (.var "x")) (.pow (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C"))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2))))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int (2))) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int (2))))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2)))) (.int (0))]
  independent := ["A", "B", "C", "a", "b", "c", "d", "e", "f"]
  priority := 4224
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_4_2_r21"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m:21"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "A") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "A") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.var "d"))))) (.var "x")) (.pow (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C"))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2))))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "c") (.int (2))) (.var "C")) (.app2 .mul (.var "A") (.pow (.var "d") (.int (2))))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2)))) (.int (0))]
  independent := ["A", "C", "a", "b", "c", "d", "e", "f"]
  priority := 4225
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#21", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_07Rule004OneOverQuadraticBinomialInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_7_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.int (-1)))))]
  conditions := [.ne (.var "a") (.var "b")]
  independent := ["a", "b", "e", "f"]
  priority := 4233
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_10Rule004LinearPowerTimesTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_10_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.int (1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0))]
  independent := ["ImaginaryI", "c", "d", "e", "f", "m"]
  priority := 4292
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_10Rule006LinearPowerTimesTanPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_10_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int (1)))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1)))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (2))))))]
  conditions := [.gt (.int (-1)) (.var "n"), .gt (.var "m") (.int (0))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  priority := 4294
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_10Rule018LinearPowerOverLinearInTanReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_10_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m:18"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "ImaginaryI") (.var "b")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.pow (.app2 .add (.var "a") (.app2 .mul (.var "ImaginaryI") (.var "b"))) (.int (2))) (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .int (.var "m"), .gt (.var "m") (.int (0))]
  independent := ["ImaginaryI", "a", "b", "c", "d", "e", "f", "m"]
  priority := 4305
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst_not_holds_real_integer_exponents : ¬ rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst.conditions rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst.body rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst.result rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" then (1 : ℝ) else if s = "d" then (1 : ℝ) else if s = "e" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" then (1 : ℝ) else if s = "d" then (1 : ℝ) else if s = "e" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst, Condition.Holds, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rubi04_05_02_02Rule017SqrtCscTimesSqrtOfLinearInCscOverLinearInCscExpansionCopyFirst, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, assignmentWithIntegralValues] at h

theorem rubi04_05_10Rule004LinearPowerTimesCscReductionCopyFirst_not_holds_real_integer_exponents : ¬ rubi04_05_10Rule004LinearPowerTimesCscReductionCopyFirst.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi04_05_10Rule004LinearPowerTimesCscReductionCopyFirst.conditions rubi04_05_10Rule004LinearPowerTimesCscReductionCopyFirst.body rubi04_05_10Rule004LinearPowerTimesCscReductionCopyFirst.result rubi04_05_10Rule004LinearPowerTimesCscReductionCopyFirst.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine not_reductionHolds_of_residual_integrand_undefined (fun s => if s = "e" then (3 : ℝ) else if s = "m" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rubi04_05_10Rule004LinearPowerTimesCscReductionCopyFirst, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rubi04_05_10Rule004LinearPowerTimesCscReductionCopyFirst, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rubi04_05_10Rule004LinearPowerTimesCscReductionCopyFirst, Condition.Holds, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rubi04_05_10Rule004LinearPowerTimesCscReductionCopyFirst, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "C") (.var "n")) (.app2 .mul (.var "A") (.app2 .add (.var "n") (.int 1))))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "C") (.var "n")) (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ge (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.var "f") (.var "n")) (.int 0)]
  priority := 18019
  description := "RUBI 4.5.4.2 #23"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):23" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#23"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have bound1 : 0 < m := by nextBound guard1
  have guard2 := hcs (rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have bound2 : n ≤ -1 := by nextBound guard2
  have guard3 := hcs (rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard3

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) = W0
  have dom1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power1_1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^n = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom1)
  have power1_2 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "C") (.var "n")) (.app2 .mul (.var "A") (.app2 .add (.var "n") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "C") (.var "n")) (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ge (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.var "f") (.var "n")) (.int 0)]
  priority := 18038
  description := "RUBI 4.5.4.2 #24"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):24" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#24"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have bound1 : 0 < m := by nextBound guard1
  have guard2 := hcs (rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have bound2 : n ≤ -1 := by nextBound guard2
  have guard3 := hcs (rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard3

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) = W0
  have dom1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power1_1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^n = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom1)
  have power1_2 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.var "B") (.var "a")) (.app2 .mul (.var "A") (.var "b")))) (.app2 .mul (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.var "a") (.var "C")) (.app2 .mul (.var "B") (.var "b")))) (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.app2 .add (.var "n") (.int 1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "n")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "C", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.var "f") (.var "n")) (.int 0)]
  priority := 13375
  description := "RUBI 4.5.4.2 #3"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):3" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#3"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  have guard0 := hcs (rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard0
  have bound0 : n < -1 := by nextBound guard0
  have guard1 := hcs (rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power0_1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^n = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom0)
  have power0_2 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "C") (.var "n")) (.app2 .mul (.var "A") (.app2 .add (.var "n") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "n")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "C", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.var "f") (.var "n")) (.int 0)]
  priority := 13530
  description := "RUBI 4.5.4.2 #4"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):4" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#4"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  have guard0 := hcs (rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard0
  have bound0 : n < -1 := by nextBound guard0
  have guard1 := hcs (rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power0_1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^n = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom0)
  have power0_2 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13776
  description := "RUBI 4.5.4.2 #1"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):1" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#1"

/-- integration.rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "A") (.var "C"))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "b") (.var "C")))) (.app2 .add (.var "m") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 13376
  description := "RUBI 4.5.4.2 #10"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):10" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#10"

/-- integration.rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C")))) (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1)))))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 13778
  description := "RUBI 4.5.4.2 #19"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):19" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#19"

/-- integration.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13578
  description := "RUBI 4.5.4.2 #2"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):2" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#2"

/-- integration.rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")) (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 13580
  description := "RUBI 4.5.4.2 #20"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):20" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#20"

/-- integration.rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.var "a") (.var "C")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app2 .mul (.var "b") (.var "C")))) (.app2 .add (.var "m") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 13579
  description := "RUBI 4.5.4.2 #9"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):9" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#9"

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

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.conditions rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body
    rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.result rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, RealFunctions.csc] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body →
      (m < 0 → env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) ∧
          (k < 0 → env "c" + env "d" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) ∧
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, hkn, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) *
        (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k *
        (env "a" - env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, hkn, RealFunctions.csc, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.result) = fun w => -(env "C") * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
            (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k *
            (env "A" + env "C" * ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2) := by
      simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = P
    generalize (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k = Q
    generalize (Real.sin (env "e" + env "f" * t))⁻¹ = Y
    field_simp
    ring

theorem rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.conditions rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.body
    rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.result rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, RealFunctions.csc] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.body →
      (m < 0 → env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) ∧
          (k < 0 → env "c" + env "d" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) ∧
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, hkn, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) *
        (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
        (Real.sin (env "e" + env "f" * t))⁻¹)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, hkn, RealFunctions.csc, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
            (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k *
            (env "A" + env "B" * (Real.sin (env "e" + env "f" * t))⁻¹ + env "C" *
            ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2) := by
      simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = P
    generalize (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k = Q
    generalize (Real.sin (env "e" + env "f" * t))⁻¹ = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
    rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  have hn1v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  have hn2_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        RealFunctions.csc] at h hn1 hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1)) *
        ((((env "a" * env "b") * (env "A" + env "C")) * (env "m" + 1)) +
        (((-1) *
        (((env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C")) +
        ((env "b" * ((env "A" * env "b") + (env "b" * env "C"))) * (env "m" + 1)))) *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result) =
            fun w => (((((-1) * ((env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C"))) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            (1 * (((env "b" * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        (env "A" + (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) *
        ((env "A" * (env "b") ^ 2) +
        ((env "a") ^ 2 *
        env "C"))))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t (((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "A"*env "a"*env "b"^2*S + 2*env "A"*env "b"^3 + env "C"*env "a"^3*S +
          2*env "C"*env "a"^2*env "b") * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "A"*env "a"^2*env "b"^2*env "f"*P*S^2 +
          env "A"*env "a"*env "b"^3*env "f"*P*S*((m : ℤ) : ℝ) +
          3*env "A"*env "a"*env "b"^3*env "f"*P*S + env "A"*env "b"^4*env "f"*P*((m : ℤ) : ℝ) +
          2*env "A"*env "b"^4*env "f"*P + env "C"*env "a"^4*env "f"*P*S^2 +
          env "C"*env "a"^3*env "b"*env "f"*P*S*((m : ℤ) : ℝ) +
          3*env "C"*env "a"^3*env "b"*env "f"*P*S +
          env "C"*env "a"^2*env "b"^2*env "f"*P*((m : ℤ) : ℝ) +
          2*env "C"*env "a"^2*env "b"^2*env "f"*P) * hP

theorem rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.conditions rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.body
    rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.result rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate])
  have hn0v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate])
  have hn2_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        RealFunctions.csc] at h hn0 hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1)) *
        ((((env "b" * (env "m" + 1)) *
        ((((-1) * env "a") * ((env "b" * env "B") + (((-1) * env "a") * env "C"))) +
        (env "A" * (env "b") ^ 2))) +
        ((((env "b" * env "B") * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1)))) +
        (((-1) * env "a") *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1))))))) *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        ((((((-1) * env "b") * env "C") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.result) =
            fun w => ((((env "a" *
            (((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C"))) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((-1) *
            ((((env "b") ^ 2 * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.body =
        (((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2 *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        ((env "A" + (env "B" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "a" *
        (((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
        ((env "a") ^ 2 *
        env "C"))))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t ((((((env "b") ^ 2 * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "a"^2*env "b"^2*S^2 - 2*env "A"*env "a"*env "b"^3*S +
          env "B"*env "a"^3*env "b"*S^2 + 2*env "B"*env "a"^2*env "b"^2*S - env "C"*env "a"^4*S^2 -
          2*env "C"*env "a"^3*env "b"*S) * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "a"^3*env "b"^2*env "f"*P*S^3 -
          env "A"*env "a"^2*env "b"^3*env "f"*P*S^2*((m : ℤ) : ℝ) -
          3*env "A"*env "a"^2*env "b"^3*env "f"*P*S^2 -
          env "A"*env "a"*env "b"^4*env "f"*P*S*((m : ℤ) : ℝ) -
          2*env "A"*env "a"*env "b"^4*env "f"*P*S + env "B"*env "a"^4*env "b"*env "f"*P*S^3 +
          env "B"*env "a"^3*env "b"^2*env "f"*P*S^2*((m : ℤ) : ℝ) +
          3*env "B"*env "a"^3*env "b"^2*env "f"*P*S^2 +
          env "B"*env "a"^2*env "b"^3*env "f"*P*S*((m : ℤ) : ℝ) +
          2*env "B"*env "a"^2*env "b"^3*env "f"*P*S - env "C"*env "a"^5*env "f"*P*S^3 -
          env "C"*env "a"^4*env "b"*env "f"*P*S^2*((m : ℤ) : ℝ) -
          3*env "C"*env "a"^4*env "b"*env "f"*P*S^2 -
          env "C"*env "a"^3*env "b"^2*env "f"*P*S*((m : ℤ) : ℝ) -
          2*env "C"*env "a"^3*env "b"^2*env "f"*P*S) * hP

theorem rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.conditions rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.body
    rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.result rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate])
  have hn0v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate])
  have hn2_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        RealFunctions.csc] at h hn0 hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1)) *
        ((((env "b" * (env "m" + 1)) * (((env "a") ^ 2 * env "C") + (env "A" * (env "b") ^ 2))) +
        ((((-1) * env "a") *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1)))))) *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        ((((((-1) * env "b") * env "C") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.result) =
            fun w => ((((env "a" * ((env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C"))) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((-1) *
            ((((env "b") ^ 2 * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.body =
        (((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2 *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        (env "A" + (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "a" *
        ((env "A" * (env "b") ^ 2) +
        ((env "a") ^ 2 *
        env "C"))))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t ((((((env "b") ^ 2 * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "a"^2*env "b"^2*S^2 - 2*env "A"*env "a"*env "b"^3*S -
          env "C"*env "a"^4*S^2 - 2*env "C"*env "a"^3*env "b"*S) * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "a"^3*env "b"^2*env "f"*P*S^3 -
          env "A"*env "a"^2*env "b"^3*env "f"*P*S^2*((m : ℤ) : ℝ) -
          3*env "A"*env "a"^2*env "b"^3*env "f"*P*S^2 -
          env "A"*env "a"*env "b"^4*env "f"*P*S*((m : ℤ) : ℝ) -
          2*env "A"*env "a"*env "b"^4*env "f"*P*S - env "C"*env "a"^5*env "f"*P*S^3 -
          env "C"*env "a"^4*env "b"*env "f"*P*S^2*((m : ℤ) : ℝ) -
          3*env "C"*env "a"^4*env "b"*env "f"*P*S^2 -
          env "C"*env "a"^3*env "b"^2*env "f"*P*S*((m : ℤ) : ℝ) -
          2*env "C"*env "a"^3*env "b"^2*env "f"*P*S) * hP

theorem rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body
    rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.result rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  have hn1v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  have hn2_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        RealFunctions.csc] at h hn1 hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1)) *
        (((env "b" *
        (((env "a" * env "A") + (((-1) * env "b") * env "B")) + (env "a" * env "C"))) *
        (env "m" + 1)) +
        (((-1) *
        ((((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
        ((env "a") ^ 2 * env "C")) +
        ((env "b" * (((env "A" * env "b") + (((-1) * env "a") * env "B")) + (env "b" * env "C"))) *
        (env "m" + 1)))) * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.result) =
            fun w => (((((-1) *
            (((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C"))) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            (1 * (((env "b" * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        ((env "A" + (env "B" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) *
        (((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
        ((env "a") ^ 2 *
        env "C"))))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t (((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "A"*env "a"*env "b"^2*S + 2*env "A"*env "b"^3 -
          env "B"*env "a"^2*env "b"*S - 2*env "B"*env "a"*env "b"^2 + env "C"*env "a"^3*S +
          2*env "C"*env "a"^2*env "b") * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "A"*env "a"^2*env "b"^2*env "f"*P*S^2 +
          env "A"*env "a"*env "b"^3*env "f"*P*S*((m : ℤ) : ℝ) +
          3*env "A"*env "a"*env "b"^3*env "f"*P*S + env "A"*env "b"^4*env "f"*P*((m : ℤ) : ℝ) +
          2*env "A"*env "b"^4*env "f"*P - env "B"*env "a"^3*env "b"*env "f"*P*S^2 -
          env "B"*env "a"^2*env "b"^2*env "f"*P*S*((m : ℤ) : ℝ) -
          3*env "B"*env "a"^2*env "b"^2*env "f"*P*S -
          env "B"*env "a"*env "b"^3*env "f"*P*((m : ℤ) : ℝ) -
          2*env "B"*env "a"*env "b"^3*env "f"*P + env "C"*env "a"^4*env "f"*P*S^2 +
          env "C"*env "a"^3*env "b"*env "f"*P*S*((m : ℤ) : ℝ) +
          3*env "C"*env "a"^3*env "b"*env "f"*P*S +
          env "C"*env "a"^2*env "b"^2*env "f"*P*((m : ℤ) : ℝ) +
          2*env "C"*env "a"^2*env "b"^2*env "f"*P) * hP

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4542r7` with the condition `f ≠ 0`. -/
def rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction with
    id := rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m"),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.2 #7: raising `m` by 1. -/
theorem rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions
      rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body
        rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.result
      rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, he1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hbb.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4542r8` with the condition `f ≠ 0`. -/
def rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction with
    id := rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m"),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.2 #8: raising `m` by 1. -/
theorem rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
        rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result
      rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, he1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hbb.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4542r13` with the condition `f ≠ 0`. -/
def rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction with
    id := rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.2 #13: raising `m` by 1. -/
theorem rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.conditions
      rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.body
        rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.result
      rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := fc.csc_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi4542r14` with the condition `f ≠ 0`. -/
def rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction with
    id := rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.2 #14: raising `m` by 1. -/
theorem rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.body
        rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.result
      rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := fc.csc_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.2 #1: raising `m` by 1. -/
theorem rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.conditions
      rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.body
      rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.result rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (c + d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : c + d * cn = z4 at *
  field_simp
  subst hz2 hz4
  clear hn1 hg1 hb20 hb40
  grind

theorem rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_real : rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_complex : rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #2: raising `m` by 1. -/
theorem rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.conditions
      rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body
      rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.result rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (c + d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : c + d * cn = z4 at *
  field_simp
  subst hz2 hz4
  clear hn1 hg1 hb20 hb40
  grind

theorem rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_complex : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #3: raising `n` by 1. -/
theorem rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.conditions
      rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.body
      rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.result rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hn2 hg1 hb20
  grind

theorem rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #4: raising `n` by 1. -/
theorem rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.body
      rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.result rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hn2 hg1 hb20
  grind

theorem rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #5: rewriting as another integral. -/
theorem rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.conditions
      rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.body
      rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.result rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((((hcs').const_mul _).mul hco).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb2.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  generalize hw1 : n + 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.conditions rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.body
    rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.result rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.integrals
  intro env hc t hF
  have hn1_0 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction])
  have hn1_1 : env "n" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "n") (.int 2)) (.int 0)) (by simp [rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction])
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "d" * (Real.sin ((env "e" + (env "f" * w))))⁻¹) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn1_0 hn1_1 ⊢
    tauto
  · simp only [rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m) *
        ((((env "A" * env "a") * (env "n" + 2)) +
        ((((env "B" * env "a") * (env "n" + 2)) +
        (env "b" * ((env "C" * (env "n" + 1)) + (env "A" * (env "n" + 2))))) *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        ((((env "a" * env "C") + (env "B" * env "b")) * (env "n" + 2)) *
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.result) =
            fun w => (((((((-1) * env "b") * env "C") * (Real.sin ((env "e" + (env "f" * w))))⁻¹) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "d" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ^ (m)) *
            ((env "f" * (env "n" + 2)))⁻¹) + (1 * ((env "n" + 2))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction.body =
        (((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m) *
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) *
        ((env "A" + (env "B" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((-1) * env "b") *
        env "C"))).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) ((hasDerivAt_const t (env "d")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)))).mul (hasDerivAt_const t (((env "f" * (env "n" + 2)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hn1_1c : ((m : ℤ) : ℝ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (2*env "C"*env "b") * hP
    · have hdm : (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ m =
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 1) =
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 2) =
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "C"*env "b"*env "d"*env "f"*P*((m : ℤ) : ℝ) +
          2*env "C"*env "b"*env "d"*env "f"*P) * hP

/-- 4.5.4.2 #6: rewriting as another integral. -/
theorem rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.conditions
      rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.body
      rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.result rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((((hcs').const_mul _).mul hco).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb2.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  generalize hw1 : n + 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.conditions rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.body
    rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.result rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.integrals
  intro env hc t hF
  have hn1_0 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction])
  have hn1_1 : env "n" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "n") (.int 2)) (.int 0)) (by simp [rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction])
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "d" * (Real.sin ((env "e" + (env "f" * w))))⁻¹) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn1_0 hn1_1 ⊢
    tauto
  · simp only [rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m) *
        ((((env "A" * env "a") * (env "n" + 2)) +
        ((env "b" * ((env "C" * (env "n" + 1)) + (env "A" * (env "n" + 2)))) *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        (((env "a" * env "C") * (env "n" + 2)) *
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.result) =
            fun w => (((((((-1) * env "b") * env "C") * (Real.sin ((env "e" + (env "f" * w))))⁻¹) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "d" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ^ (m)) *
            ((env "f" * (env "n" + 2)))⁻¹) + (1 * ((env "n" + 2))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction.body =
        (((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m) *
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) *
        (env "A" + (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((-1) * env "b") *
        env "C"))).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) ((hasDerivAt_const t (env "d")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)))).mul (hasDerivAt_const t (((env "f" * (env "n" + 2)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hn1_1c : ((m : ℤ) : ℝ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (2*env "C"*env "b") * hP
    · have hdm : (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ m =
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 1) =
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 2) =
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "C"*env "b"*env "d"*env "f"*P*((m : ℤ) : ℝ) +
          2*env "C"*env "b"*env "d"*env "f"*P) * hP

/-- 4.5.4.2 #9: raising `m` by 1. -/
theorem rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions
      rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body
      rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.result rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #10: raising `m` by 1. -/
theorem rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
      rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #11: rewriting as another integral. -/
theorem rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.conditions
      rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.body
      rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.result rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn1, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : m + 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.conditions rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.body
    rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.result rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.integrals
  intro env hc t hF
  have hn1_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
  have hn1_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
  have hn1_2 : env "m" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 2)) (.int 0)) (by simp [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn1_0 hn1_1 hn1_2 ⊢
    tauto
  · simp only [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        ((((env "b" * env "A") * (env "m" + 2)) + ((env "b" * env "C") * (env "m" + 1))) +
        ((((env "b" * env "B") * (env "m" + 2)) + (((-1) * env "a") * env "C")) *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.result) =
            fun w => (((((-1) * env "C") *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 2)))⁻¹) + (1 * ((env "b" * (env "m" + 2)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        ((env "A" + (env "B" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) *
        env "C"))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 2)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn1_2c : ((m : ℤ) : ℝ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "C"*env "a"*S + 2*env "C"*env "b") * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "C"*env "a"^2*env "f"*P*S^2 +
          env "C"*env "a"*env "b"*env "f"*P*S*((m : ℤ) : ℝ) +
          3*env "C"*env "a"*env "b"*env "f"*P*S + env "C"*env "b"^2*env "f"*P*((m : ℤ) : ℝ) +
          2*env "C"*env "b"^2*env "f"*P) * hP

/-- 4.5.4.2 #12: rewriting as another integral. -/
theorem rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions
      rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body
      rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn1, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : m + 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body
    rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals
  intro env hc t hF
  have hn1_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
  have hn1_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
  have hn1_2 : env "m" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 2)) (.int 0)) (by simp [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn1_0 hn1_1 hn1_2 ⊢
    tauto
  · simp only [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        ((((env "b" * env "A") * (env "m" + 2)) + ((env "b" * env "C") * (env "m" + 1))) +
        ((((-1) * env "a") * env "C") * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result) =
            fun w => (((((-1) * env "C") *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 2)))⁻¹) + (1 * ((env "b" * (env "m" + 2)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        (env "A" + (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) *
        env "C"))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 2)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn1_2c : ((m : ℤ) : ℝ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "C"*env "a"*S + 2*env "C"*env "b") * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "C"*env "a"^2*env "f"*P*S^2 +
          env "C"*env "a"*env "b"*env "f"*P*S*((m : ℤ) : ℝ) +
          3*env "C"*env "a"*env "b"*env "f"*P*S + env "C"*env "b"^2*env "f"*P*((m : ℤ) : ℝ) +
          2*env "C"*env "b"^2*env "f"*P) * hP

/-- 4.5.4.2 #17: rewriting as another integral. -/
theorem rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.conditions
      rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.body
      rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.result rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  casesm* _ ∧ _
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hb40 (by ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  have q1 : m * C * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : m + n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  grind

theorem rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_real : rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.5.4.2 #17 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.conditions rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.body rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.result rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.conditions ++ []) rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.body rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.result
      rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero_or_identity R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  have i0 : I.toInt? (0 : 𝕜) = some 0 := by simpa using I.toInt?_cast 0
  refine (fun q r => ⟨q.1, q.2.1, q.2.2, r⟩ : (_ ∧ _ ∧ _) → _ → _) ?_ ?_
  · integer_reading [rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction] at hc h0
    clear hF h i0
    generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b,
      env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
    casesm* _ ∧ _
    casesm* Exists _, And _ _
    subst_vars
    try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
    integer_obligations []
  have hab : ¬(env "a" = 0 ∧ env "b" = 0) := fun h =>
    hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction]) |>.2.2 (by simpa [eval] using h.2)
  by_cases hd : env "d" = 0
  · obtain ⟨k, hk, hk0⟩ : ∃ k : ℤ, env "n" = k ∧ 0 ≤ k := by
      obtain ⟨⟨-, -, -, k, hk, h1⟩, -⟩ := h0
      exact ⟨k, by simpa [eval] using (I.toInt?_eq _ _).1 hk, by
        by_contra h2
        exact h1 (by omega) (by simp [eval, hd])⟩
    obtain rfl | hk0 := hk0.eq_or_lt
    · -- with `n = 0`, the value of `derivativeExpr` doesn't matter
      have hn : env "n" = 0 := by simpa using hk
      have closed : ∀ c ∈ rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.conditions, conditionHasClosedExponents c = true := by decide
      have hc' : ∀ c ∈ rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.conditions, c.Holds I (Function.update env "d" 1) := by
        have := fun c hm => hc c (List.mem_append_left _ hm)
        simpa [rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, Condition.Holds, Defined, eval] using this
      have hF' : ∀ᶠ v in 𝓝 t,
          Defined I (Function.update (Function.update env "d" 1) "x" v) rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.body := by
        filter_upwards [hF] with v hv
        simpa [rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, Defined, eval, hd, hn, i0] using hv
      have key := (fun q : _ ∧ _ ∧ _ ∧ _ => h.integrand_eq_deriv_add_of_integer_exponents R rfl rfl rfl (by decide)
        (by decide) (by decide) (Function.update env "d" 1)
        (fun c hm => R.powers.conditionHoldsWithPowers _ c (closed c hm) (hc' c hm)) t hF' q.1 q.2.1 q.2.2.1
        q.2.2.2) (by
          integer_reading [rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction] at hc h0
          clear hF h hc' hF' closed i0 hd hk
          generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b,
            env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
          casesm* _ ∧ _
          casesm* Exists _, And _ _
          subst_vars
          try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
          have z0 := T.eventually_add_mul_csc_ne_zero_of_or e hab (f := f) (by assumption) t
          have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
          integer_obligations [z0, z1])
      right
      simpa [rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, eval, derivativeExpr, hd, hn, i0] using key
    · -- the second base is 0 everywhere, and both sides are 0
      have h1 : (0 : 𝕜) ^ k = 0 := zero_zpow k hk0.ne'
      exact .inr (by simp [rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, eval, derivativeExpr, hd, hk, I.toInt?_cast, h1])
  left
  integer_reading [rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction] at hc h0
  clear hF h i0
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b,
    env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  casesm* Exists _, And _ _
  subst_vars
  try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
  have z0 := T.eventually_add_mul_csc_ne_zero_of_or e hab (f := f) (by assumption) t
  have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
  integer_obligations [z0, z1]

theorem rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.Holds .real :=
  rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_real

theorem rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_complex_integer_exponents : rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.Holds .complex :=
  rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_complex

end

/-- 4.5.4.2 #18: rewriting as another integral. -/
theorem rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.conditions
      rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.body
      rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.result rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  casesm* _ ∧ _
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hb40 (by ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  have q1 : m * C * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : m + n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  grind

theorem rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.5.4.2 #18 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.conditions rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.body rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.result rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.conditions ++ []) rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.body rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.result
      rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero_or_identity R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  have i0 : I.toInt? (0 : 𝕜) = some 0 := by simpa using I.toInt?_cast 0
  refine (fun q r => ⟨q.1, q.2.1, q.2.2, r⟩ : (_ ∧ _ ∧ _) → _ → _) ?_ ?_
  · integer_reading [rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction] at hc h0
    clear hF h i0
    generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = derivativeExpr,
      env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
    casesm* _ ∧ _
    casesm* Exists _, And _ _
    subst_vars
    try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
    integer_obligations []
  have hab : ¬(env "a" = 0 ∧ env "b" = 0) := fun h =>
    hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction]) |>.2.2 (by simpa [eval] using h.2)
  by_cases hd : env "d" = 0
  · obtain ⟨k, hk, hk0⟩ : ∃ k : ℤ, env "n" = k ∧ 0 ≤ k := by
      obtain ⟨⟨-, -, -, k, hk, h1⟩, -⟩ := h0
      exact ⟨k, by simpa [eval] using (I.toInt?_eq _ _).1 hk, by
        by_contra h2
        exact h1 (by omega) (by simp [eval, hd])⟩
    obtain rfl | hk0 := hk0.eq_or_lt
    · -- with `n = 0`, the value of `derivativeExpr` doesn't matter
      have hn : env "n" = 0 := by simpa using hk
      have closed : ∀ c ∈ rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.conditions, conditionHasClosedExponents c = true := by decide
      have hc' : ∀ c ∈ rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.conditions, c.Holds I (Function.update env "d" 1) := by
        have := fun c hm => hc c (List.mem_append_left _ hm)
        simpa [rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, Condition.Holds, Defined, eval] using this
      have hF' : ∀ᶠ v in 𝓝 t,
          Defined I (Function.update (Function.update env "d" 1) "x" v) rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.body := by
        filter_upwards [hF] with v hv
        simpa [rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, Defined, eval, hd, hn, i0] using hv
      have key := (fun q : _ ∧ _ ∧ _ ∧ _ => h.integrand_eq_deriv_add_of_integer_exponents R rfl rfl rfl (by decide)
        (by decide) (by decide) (Function.update env "d" 1)
        (fun c hm => R.powers.conditionHoldsWithPowers _ c (closed c hm) (hc' c hm)) t hF' q.1 q.2.1 q.2.2.1
        q.2.2.2) (by
          integer_reading [rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction] at hc h0
          clear hF h hc' hF' closed i0 hd hk
          generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = derivativeExpr,
            env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
          casesm* _ ∧ _
          casesm* Exists _, And _ _
          subst_vars
          try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
          have z0 := T.eventually_add_mul_csc_ne_zero_of_or e hab (f := f) (by assumption) t
          have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
          integer_obligations [z0, z1])
      right
      simpa [rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, eval, derivativeExpr, hd, hn, i0] using key
    · -- the second base is 0 everywhere, and both sides are 0
      have h1 : (0 : 𝕜) ^ k = 0 := zero_zpow k hk0.ne'
      exact .inr (by simp [rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, eval, derivativeExpr, hd, hk, I.toInt?_cast, h1])
  left
  integer_reading [rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction] at hc h0
  clear hF h i0
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = derivativeExpr,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  casesm* Exists _, And _ _
  subst_vars
  try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
  have z0 := T.eventually_add_mul_csc_ne_zero_of_or e hab (f := f) (by assumption) t
  have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
  integer_obligations [z0, z1]

theorem rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.Holds .real :=
  rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_real

theorem rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_complex_integer_exponents : rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.Holds .complex :=
  rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_complex

end

/-- 4.5.4.2 #19: raising `m` by 1. -/
theorem rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.conditions
      rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.body
      rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.result rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate_holds_real : rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate_holds_complex : rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #20: raising `m` by 1. -/
theorem rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.conditions
      rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.body
      rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.result rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb20
  grind

theorem rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_real : rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_complex : rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #21: rewriting as another integral. -/
theorem rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.conditions
      rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.body
      rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.result rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn2, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((((hcs').const_mul _).mul hco).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 3 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hn4 hb20
  grind

theorem rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.conditions rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.body
    rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.result rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.integrals
  intro env hc t hF
  have hn2_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
  have hn2_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
  have hn2_2 : env "m" + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 3)) (.int 0)) (by simp [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        (((env "a" * env "C") +
        ((env "b" * ((env "C" * (env "m" + 2)) + (env "A" * (env "m" + 3)))) *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        (((-1) * (((2 * env "a") * env "C") + ((((-1) * env "b") * env "B") * (env "m" + 3)))) *
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.result) =
            fun w => ((((((-1) * env "C") * (Real.sin ((env "e" + (env "f" * w))))⁻¹) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 3)))⁻¹) + (1 * ((env "b" * (env "m" + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction.body =
        (((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2 *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        ((env "A" + (env "B" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "C"))).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (2*env "C"*env "a"*S + 3*env "C"*env "b") * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (2*env "C"*env "a"^2*env "f"*P*S^2 +
          env "C"*env "a"*env "b"*env "f"*P*S*((m : ℤ) : ℝ) +
          5*env "C"*env "a"*env "b"*env "f"*P*S + env "C"*env "b"^2*env "f"*P*((m : ℤ) : ℝ) +
          3*env "C"*env "b"^2*env "f"*P) * hP

/-- 4.5.4.2 #22: rewriting as another integral. -/
theorem rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions
      rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body
      rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn2, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((((hcs').const_mul _).mul hco).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 3 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hn4 hb20
  grind

theorem rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body
    rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals
  intro env hc t hF
  have hn2_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
  have hn2_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
  have hn2_2 : env "m" + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 3)) (.int 0)) (by simp [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        (((env "a" * env "C") +
        ((env "b" * ((env "C" * (env "m" + 2)) + (env "A" * (env "m" + 3)))) *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹)) +
        ((((-2) * env "a") * env "C") * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result) =
            fun w => ((((((-1) * env "C") * (Real.sin ((env "e" + (env "f" * w))))⁻¹) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 3)))⁻¹) + (1 * ((env "b" * (env "m" + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body =
        (((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2 *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        (env "A" + (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "C"))).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (2*env "C"*env "a"*S + 3*env "C"*env "b") * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (2*env "C"*env "a"^2*env "f"*P*S^2 +
          env "C"*env "a"*env "b"*env "f"*P*S*((m : ℤ) : ℝ) +
          5*env "C"*env "a"*env "b"*env "f"*P*S + env "C"*env "b"^2*env "f"*P*((m : ℤ) : ℝ) +
          3*env "C"*env "b"^2*env "f"*P) * hP

/-- 4.5.4.2 #23: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.conditions
      rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.body
      rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.result rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hg1 hb20 hb40
  grind

theorem rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_real : rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_complex : rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #24: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.conditions
      rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.body
      rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.result rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hg1 hb20 hb40
  grind

theorem rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_real : rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_complex : rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #25: lowering `m` by 1. -/
theorem rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.conditions
      rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.body
      rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.result rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn2 hn3 hb20 hb40
  grind

theorem rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_real : rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

/-- integration.rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "n"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app2 .add (.var "m") (.var "n")))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "m"))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "C", "n", "m"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 18665
  description := "RUBI 4.5.4.2 #25"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):25" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#25"

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.5.4.2 #25 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.conditions rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.body rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.result rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.conditions ++ [.ne (.var "m") (.int 0)]) rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.body rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.result
      rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero_or_identity R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  have i0 : I.toInt? (0 : 𝕜) = some 0 := by simpa using I.toInt?_cast 0
  refine (fun q r => ⟨q.1, q.2.1, q.2.2, r⟩ : (_ ∧ _ ∧ _) → _ → _) ?_ ?_
  · integer_reading [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction] at hc h0
    clear hF h i0
    generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b,
      env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
    casesm* _ ∧ _
    casesm* Exists _, And _ _
    subst_vars
    try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
    integer_obligations []
  by_cases hab : env "a" = 0 ∧ env "b" = 0
  · -- the first base is 0 everywhere, and both sides are 0
    obtain ⟨ha, hb⟩ := hab
    integer_reading [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction] at hc h0
    obtain ⟨k, hk, hk0⟩ : ∃ k : ℤ, env "m" = k ∧ 0 < k := by
      clear hF h
      casesm* _ ∧ _
      casesm* Exists _, And _ _
      refine ⟨_, by assumption, ?_⟩
      simp_all
      omega
    have h1 : (0 : 𝕜) ^ k = 0 := zero_zpow k hk0.ne'
    exact .inr (by simp [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, eval, derivativeExpr, ha, hb, hk, I.toInt?_cast, h1])
  by_cases hd : env "d" = 0
  · obtain ⟨k, hk, hk0⟩ : ∃ k : ℤ, env "n" = k ∧ 0 ≤ k := by
      obtain ⟨⟨-, -, -, k, hk, h1⟩, -⟩ := h0
      exact ⟨k, by simpa [eval] using (I.toInt?_eq _ _).1 hk, by
        by_contra h2
        exact h1 (by omega) (by simp [eval, hd])⟩
    obtain rfl | hk0 := hk0.eq_or_lt
    · -- with `n = 0`, the value of `derivativeExpr` doesn't matter
      have hn : env "n" = 0 := by simpa using hk
      have closed : ∀ c ∈ rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.conditions, conditionHasClosedExponents c = true := by decide
      have hc' : ∀ c ∈ rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.conditions, c.Holds I (Function.update env "d" 1) := by
        have := fun c hm => hc c (List.mem_append_left _ hm)
        simpa [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, Condition.Holds, Defined, eval] using this
      have hF' : ∀ᶠ v in 𝓝 t,
          Defined I (Function.update (Function.update env "d" 1) "x" v) rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.body := by
        filter_upwards [hF] with v hv
        simpa [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, Defined, eval, hd, hn, i0] using hv
      have key := (fun q : _ ∧ _ ∧ _ ∧ _ => h.integrand_eq_deriv_add_of_integer_exponents R rfl rfl rfl (by decide)
        (by decide) (by decide) (Function.update env "d" 1)
        (fun c hm => R.powers.conditionHoldsWithPowers _ c (closed c hm) (hc' c hm)) t hF' q.1 q.2.1 q.2.2.1
        q.2.2.2) (by
          integer_reading [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction] at hc h0
          clear hF h hc' hF' closed i0 hd hk
          generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b,
            env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
          casesm* _ ∧ _
          casesm* Exists _, And _ _
          subst_vars
          try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
          have z0 := T.eventually_add_mul_csc_ne_zero_of_or e hab (f := f) (by assumption) t
          have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
          integer_obligations [z0, z1])
      right
      simpa [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, eval, derivativeExpr, hd, hn, i0] using key
    · -- the second base is 0 everywhere, and both sides are 0
      have h1 : (0 : 𝕜) ^ k = 0 := zero_zpow k hk0.ne'
      exact .inr (by simp [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, eval, derivativeExpr, hd, hk, I.toInt?_cast, h1])
  left
  integer_reading [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction] at hc h0
  clear hF h i0
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b,
    env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  casesm* Exists _, And _ _
  subst_vars
  try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
  have z0 := T.eventually_add_mul_csc_ne_zero_of_or e hab (f := f) (by assumption) t
  have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
  integer_obligations [z0, z1]

theorem rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.Holds .real :=
  rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_real

theorem rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_complex_integer_exponents : rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.Holds .complex :=
  rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_complex

end

theorem rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction) rfl [] (by simp [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate]) (by simp) rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_real

theorem rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction) rfl [] (by simp [rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate]) (by simp) rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 4.5.4.2 #15: raising `n` by 1. -/
theorem rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.conditions
      rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.body
      rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.result rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  casesm* _ ∧ _
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hb40 (by ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  have q1 : m * A * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  field_simp
  subst hz2 hz4
  grind

theorem rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_real : rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_complex : rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.2 #16: raising `n` by 1. -/
theorem rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.conditions
      rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.body
      rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.result rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  casesm* _ ∧ _
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hb40 (by ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  have q1 : m * A * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  field_simp
  subst hz2 hz4
  grind

theorem rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_real : rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_complex : rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.HoldsForAllExponents .complex :=
  rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- `rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy` with the condition that it needs where a power with an integer exponent has its usual
value at base 0. -/
def rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate : CalculusRule :=
  { rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy with
    id := rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.id ++ "Nondegenerate"
    conditions := rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.conditions ++ [.ne (.var "d") (.int 0)] }

/-- 4.5.4.2 #15 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.conditions rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.body rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.result rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.integrals) :
    ReductionHolds I "x" (rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.conditions ++ [.ne (.var "d") (.int 0)]) rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.body rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.result
      rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy] at hc h0
  clear hF h
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.Holds .real :=
  rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_real

theorem rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.Holds .complex :=
  rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_complex

theorem rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_real : rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy) rfl [] (by simp +contextual [rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate])
    (by simp)
    rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_real

theorem rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_complex : rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy) rfl [] (by simp +contextual [rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate])
    (by simp)
    rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- `rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy` with the condition that it needs where a power with an integer exponent has its usual
value at base 0. -/
def rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate : CalculusRule :=
  { rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy with
    id := rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.id ++ "Nondegenerate"
    conditions := rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.conditions ++ [.ne (.var "d") (.int 0)] }

/-- 4.5.4.2 #16 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.conditions rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.body rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.result rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.integrals) :
    ReductionHolds I "x" (rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.conditions ++ [.ne (.var "d") (.int 0)]) rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.body rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.result
      rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy] at hc h0
  clear hF h
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.Holds .real :=
  rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_real

theorem rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.Holds .complex :=
  rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_complex

theorem rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_real : rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy) rfl [] (by simp +contextual [rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate])
    (by simp)
    rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_real

theorem rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_complex : rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy) rfl [] (by simp +contextual [rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate])
    (by simp)
    rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_complex

end

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting_holds_complex : rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting, rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting_holds_real : rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting, rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting_holds_real_integer_exponents : rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting, rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_real : rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction, rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule013PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule014PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy_holds_complex : rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy, rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy_holds_real : rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy, rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy, rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting_holds_complex : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting, rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting_holds_real : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting, rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting_holds_real_integer_exponents : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting, rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy_holds_complex : rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy, rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy_holds_real : rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy, rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy, rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_complex : rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy, rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ge (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_real : rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy, rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ge (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy, rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ge (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_complex : rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy, rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ge (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_real : rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy, rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ge (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy, rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ge (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction, rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_real : rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction, rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction, rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents
