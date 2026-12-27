module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.1.2.2, source ordinal 69. -/
def rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:69"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "g") (.int 2)) (.pow (.app2 .mul (.var "a") (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1)), (.or (.gt (.int (-1)) (.var "n")) (.eq (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))), (.or (.gt (.int (-1)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3463
  description := "Rubi 4.17.3.0 4.1.2.2 #69"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:69", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#69", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.2.2, source ordinal 70. -/
def rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:70"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "g") (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3464
  description := "Rubi 4.17.3.0 4.1.2.2 #70"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:70", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#70", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.2.2, source ordinal 73. -/
def rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:73"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "d")) (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.int (-1)) (.var "p")), (.gt (.var "n") (.int 0))]
  priority := 3466
  description := "Rubi 4.17.3.0 4.1.2.2 #73"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:73", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#73", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.2.2, source ordinal 74. -/
def rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:74"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.int (-1)) (.var "p"))]
  priority := 3467
  description := "Rubi 4.17.3.0 4.1.2.2 #74"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:74", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#74", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.2.2, source ordinal 79. -/
def rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:79"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int (-1))), (.gt (.int 1) (.var "p")), (.gt (.var "n") (.int 0)),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3472
  description := "Rubi 4.17.3.0 4.1.2.2 #79"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:79", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#79", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.2.2, source ordinal 80. -/
def rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:80"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int (-1))), (.gt (.int 1) (.var "p")), (.gt (.int 0) (.var "n")),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3473
  description := "Rubi 4.17.3.0 4.1.2.2 #80"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:80", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#80", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.1.2.2, source ordinal 68. -/
def rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:68"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "g") (.int 2)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "g") (.int 2))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.int (-1)))) (.var "I2")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2))) (.int (-1)))) (.var "I3"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1)), (.or (.ge (.int (-2)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))))), (.or (.ge (.int (-2)) (.var "n")) (.eq (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3462
  description := "Rubi 4.17.3.0 4.1.2.2 #68"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:68", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#68", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.2.2, source ordinal 72. -/
def rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:72"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I2")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I3"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.int (-1)) (.var "p")), (.gt (.var "n") (.int 1))]
  priority := 3465
  description := "Rubi 4.17.3.0 4.1.2.2 #72"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:72", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#72", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.2.2 #78 -/
def rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13124
  description := "RUBI 4.1.2.2 #78"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:78" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#78"

end

section
open Calculus

/-- RUBI 4.1.2.2, Toolkit.Statements.Helpers.integrationRecovered_source rule 73 (OSR legacy ID). -/
def rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:73"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression
    (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e")
    (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-4)) (Toolkit.rootExpression (Toolkit.integerExpression 2) (Toolkit.integerExpression 2))) (Toolkit.variableExpression "g")) (Toolkit.powerExpression (Toolkit.variableExpression "f") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression
    "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression "b")) (Toolkit.powerExpression (Toolkit.variableExpression
    "g") (Toolkit.integerExpression 2))) (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b"))) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 4)))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression
    (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 4))) (Toolkit.powerExpression (Toolkit.powerExpression (Toolkit.variableExpression "g") (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))))]
  substs := [("osrIntegral1", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2))
    (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "e", "f", "g"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 103447
  description := "RUBI 4.1.2.2, source rule 73 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:73"
    "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#73" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.2.2 #64 -/
def rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction : CalculusRule where
  id := "integration.rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 6)) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2))) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.var "n") (.int 5))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 3)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 3))) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 5))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 6))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 4)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int 4))) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 6))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 5))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 6))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 4)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.app2 .add (.var "n") (.int 3))) (.app2 .add (.var "n") (.int 5))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .add (.var "n") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 5))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 6)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 4)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 5))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 6)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "m")) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 5))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 6))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 4)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.app2 .add (.int 4) (.var "n"))) (.app2 .add (.var "n") (.int 5))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 4)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 4))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 5))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 6)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 5))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int 2) (.var "m"))) (.int 13))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["e", "f", "d", "n", "a", "b", "m"]
  conditions := [.ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.app2 .add (.var "n") (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 5)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 6)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204099
  description := "RUBI 4.1.2.2 #64"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:64" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#64"

/-- RUBI 4.1.2.2 #95 -/
def rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:95"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.var "d")) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)))) (.pow (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.int 2) (.int 2))) (.var "d")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))))) (.pow (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.var "b") (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)))) (.app2 .mul (.var "a") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 4))) (.pow (.pow (.var "d") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))))) (.app2 .mul (.var "a") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 4))) (.pow (.pow (.var "d") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.int (-1)))))]
  independent := ["d", "e", "f", "a", "b"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204110
  description := "RUBI 4.1.2.2 #95"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:95" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#95"

end

end OSR.Rubi
