module

public import OSR.Core.Calculus
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionCopy : CalculusRule where
  id := "integration.release4173_4_7_8_r25"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m:25"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int (2)) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")) (.var "n")))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.app1 .exp (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int (2)) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")) (.var "n")))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")) (.var "n"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))), ("I2", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")) (.var "n"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  conditions := []
  independent := ["ImaginaryI", "a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "q"]
  priority := 5089
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#25", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionCopy : CalculusRule where
  id := "integration.release4173_4_7_8_r26"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m:26"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int (2)) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")) (.var "n")))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int (2)) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")) (.var "n")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")) (.var "n"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))), ("I2", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")) (.var "n"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  conditions := []
  independent := ["ImaginaryI", "a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "q"]
  priority := 5090
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#26", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionCopy : CalculusRule where
  id := "integration.release4173_4_7_8_r27"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int (2)) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.app1 .exp (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int (2)) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))), ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  conditions := []
  independent := ["ImaginaryI", "a", "b", "c", "d", "e", "f", "g", "h", "i", "m", "n", "q", "r"]
  priority := 5091
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionCopy : CalculusRule where
  id := "integration.release4173_4_7_8_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m:28"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int (2)) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int (2)) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))), ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  conditions := []
  independent := ["ImaginaryI", "a", "b", "c", "d", "e", "f", "g", "h", "i", "m", "n", "q", "r"]
  priority := 5092
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_7_9_r15"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:15"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 5131
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#15", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionCopy : CalculusRule where
  id := "integration.release4173_4_7_9_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:16"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 5132
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_7_9_r17"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "b") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.int (2)))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.int (1))))) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 5133
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionCopy : CalculusRule where
  id := "integration.release4173_4_7_9_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:18"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "b") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.int (2)))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.int (1))))) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 5134
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionCopy : CalculusRule where
  id := "integration.release4173_4_7_9_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:22"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 5138
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#22", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionCopy : CalculusRule where
  id := "integration.release4173_4_7_9_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  priority := 5148
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionCopy : CalculusRule where
  id := "integration.release4173_6_7_9_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:24"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  priority := 6205
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionCopy : CalculusRule where
  id := "integration.release4173_6_7_9_r30"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:30"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  priority := 6211
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#30", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionCopy : CalculusRule where
  id := "integration.release4173_6_7_9_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  priority := 6212
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionCopy : CalculusRule where
  id := "integration.release4173_7_1_4_r26"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m:26"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))) (.pow (.app2 .root (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "c") (.int (2))) (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .ne (.var "p") (.int (-1))]
  independent := ["a", "b", "c", "d", "e", "p"]
  priority := 6327
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#26", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi06_01_12Rule027XPowerTimesSinhOfBinomialReductionCopyFirst : CalculusRule where
  id := "integration.release4173_6_1_12_r27"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "n")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (0)), .gt (.var "n") (.int (0)), .gt (.app2 .add (.var "m") (.int (1))) (.var "n")]
  independent := ["c", "d", "e", "m", "n"]
  priority := 5938
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi06_01_12Rule028XPowerTimesCoshOfBinomialReductionCopyFirst : CalculusRule where
  id := "integration.release4173_6_1_12_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m:28"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "n")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (0)), .gt (.var "n") (.int (0)), .gt (.app2 .add (.var "m") (.int (1))) (.var "n")]
  independent := ["c", "d", "e", "m", "n"]
  priority := 5939
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_6_1_12_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n")))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["c", "d", "e", "m", "n"]
  priority := 5942
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Rubi
