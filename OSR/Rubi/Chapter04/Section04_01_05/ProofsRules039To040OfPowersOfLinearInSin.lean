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

def rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r39"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:39"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (3))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2)))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "n"), .ne (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (3))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "n"]
  priority := 3335
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#39", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinRewritingCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r39"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:39"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.var "x") (.var "n"))))))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.var "x") (.var "n")))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["ImaginaryI", "c", "d", "e", "m", "n"]
  priority := 3960
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#39", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r40"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:40"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.var "x") (.var "n"))))))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.var "x") (.var "n")))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["ImaginaryI", "c", "d", "e", "m", "n"]
  priority := 3961
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#40", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Rubi
