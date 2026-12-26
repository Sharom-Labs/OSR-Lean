module

public import OSR.Core.Calculus
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_2_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (2))))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.var "f")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.gt (.var "n") (.int (1)), .or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1))), .or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3157
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_3_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "b")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (2))))))]
  conditions := [.gt (.var "m") (.int (1)), .gt (.int (-1)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3187
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_3_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "a")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.gt (.var "n") (.int (1)), .gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3188
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "c")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app1 .sin (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app1 .cos (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))))), ("I2", (.app1 .sin (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2))))))]
  conditions := []
  independent := ["c", "d", "e", "f"]
  priority := 3925
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule005CosPowerTimesPowerOfLinearInSinClosedFormCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))), ("I2", (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (2))]
  independent := ["ImaginaryI", "c", "d", "e", "f", "n"]
  priority := 3926
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))), ("I2", (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (2))]
  independent := ["ImaginaryI", "c", "d", "e", "f", "n"]
  priority := 3927
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Rubi
