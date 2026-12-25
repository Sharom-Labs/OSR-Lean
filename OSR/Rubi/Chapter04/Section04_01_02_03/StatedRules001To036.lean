module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.1.2.3, source ordinal 29. -/
def rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:29"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.pow (.var "g") (.var "n")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  conditions := [(.int (.var "n")),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 3519
  description := "Rubi 4.17.3.0 4.1.2.3 #29"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:29", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#29", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:1"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "g")) (.pow (.var "d") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.var "g") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0)),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 3491
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#1", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0)),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 3492
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:14"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1))))), ("I2", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 3504
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.2.3 #2 -/
def rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy : CalculusRule where
  id := "integration.rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0)),
    .ne (.var "d") (.int 0)]
  priority := 12670
  description := "RUBI 4.1.2.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:2" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.2.3 #14 -/
def rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy : CalculusRule where
  id := "integration.rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13548
  description := "RUBI 4.1.2.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:14" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#14"

/-- RUBI 4.1.2.3 #23 -/
def rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "n")) (.pow (.var "c") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "p") (.app2 .mul (.int 2) (.var "n"))) (.int 0),
    .int (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 13549
  description := "RUBI 4.1.2.3 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:23" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#23"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.2.3 #8 -/
def rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13796
  description := "RUBI 4.1.2.3 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:8" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#8"

/-- RUBI 4.1.2.3 #35 -/
def rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.pow (.var "g") (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "m")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "m"]
  conditions := [.int (.var "m"),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 13797
  description := "RUBI 4.1.2.3 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:35" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#35"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.2.3 #1 -/
def rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy : CalculusRule where
  id := "integration.rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.ne (.var "g") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0)),
    .ne (.var "d") (.int 0)]
  priority := 18309
  description := "RUBI 4.1.2.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:1" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#1"

/-- RUBI 4.1.2.3 #9 -/
def rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "g")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "g") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0))]
  priority := 18342
  description := "RUBI 4.1.2.3 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:9" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#9"

end

section
open Calculus

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 3 (OSR legacy ID). -/
def rubi04_01_02_03Rule003SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_02_03Rule003SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinSubstitution"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:3"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression
    (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d")
    (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-2)) (Toolkit.variableExpression "b")) (Toolkit.powerExpression (Toolkit.variableExpression "f") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression "d"))) (Toolkit.productExpression
    (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "g")) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression (-1)))))]
  substs := [("osrIntegral1", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.powerExpression (Toolkit.productExpression
    (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression
    "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.integerExpression 0)), (.eq (Toolkit.sumExpression (Toolkit.powerExpression
    (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 103472
  description := "RUBI 4.1.2.3, source rule 3 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:3"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#3" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 6 (OSR legacy ID). -/
def rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:6"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression
    (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d")
    (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression
    "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "g")) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f")
    (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression
    2))) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x"))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression
    (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0)),
    .ne (.var "g") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 103475
  description := "RUBI 4.1.2.3, source rule 6 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:6"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#6" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 7 (OSR legacy ID). -/
def rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:7"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression
    (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e")
    (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d"))
    (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression
    (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression
    "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.var "c") (.int 0)]
  priority := 103476
  description := "RUBI 4.1.2.3, source rule 7 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:7"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#7" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 11 (OSR legacy ID). -/
def rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:11"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression
    2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.sumExpression (Toolkit.variableExpression
    "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.integerExpression
    (-1)))) (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d")) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression
    (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f")
    (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression
    2))) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression
    "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression
    2)) (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.integerExpression 0)), (.or (.eq (Toolkit.sumExpression
    (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)) (.eq (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1))
    (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)))]
  priority := 103480
  description := "RUBI 4.1.2.3, source rule 11 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:11"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#11" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 12 (OSR legacy ID). -/
def rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:12"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression
    2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.sumExpression (Toolkit.variableExpression
    "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d"))
    (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "g")) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f")
    (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression
    2))) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x"))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression
    (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "g") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0)),
    .ne (.var "c") (.int 0)]
  priority := 103481
  description := "RUBI 4.1.2.3, source rule 12 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:12"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#12" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 13 (OSR legacy ID). -/
def rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:13"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression
    (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin
    (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1))
    (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d")))) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression
    "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d")))) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression
    (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.productExpression
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "d")) (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.powerExpression (Toolkit.productExpression (.app1
    .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression
    "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 103482
  description := "RUBI 4.1.2.3, source rule 13 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:13"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#13" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 15 (OSR legacy ID). -/
def rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:15"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression
    (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression
    "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d")) (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1)
    (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))
    (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e")
    (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression 2))) (Toolkit.powerExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.integerExpression 0)), (.eq (Toolkit.sumExpression (Toolkit.powerExpression
    (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression
    "d"))) (Toolkit.integerExpression 0))]
  priority := 103484
  description := "RUBI 4.1.2.3, source rule 15 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:15"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#15" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 16 (OSR legacy ID). -/
def rubi04_01_02_03Rule016SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_02_03Rule016SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinSubstitution"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:16"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression
    (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression
    "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-2)) (Toolkit.variableExpression "a")) (Toolkit.powerExpression (Toolkit.variableExpression "f") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "c")) (Toolkit.powerExpression (Toolkit.variableExpression
    "x") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression (-1)))))]
  substs := [("osrIntegral1", (Toolkit.productExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression
    "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression
    "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.integerExpression 0)), (.eq (Toolkit.sumExpression (Toolkit.powerExpression
    (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression
    "d"))) (Toolkit.integerExpression 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 103485
  description := "RUBI 4.1.2.3, source rule 16 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:16"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#16" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 17 (OSR legacy ID). -/
def rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:17"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression
    (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression
    "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression
    (-1)))) (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e")
    (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression
    "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.rootExpression
    (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0)),
    .ne (.var "c") (.int 0)]
  priority := 103486
  description := "RUBI 4.1.2.3, source rule 17 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:17"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#17" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 19 (OSR legacy ID). -/
def rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:19"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression
    (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1
    .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression
    "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin
    (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (.app1
    .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.integerExpression 0)), (.eq (Toolkit.sumExpression (Toolkit.powerExpression
    (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (.eq (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1))
    (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0))]
  priority := 103488
  description := "RUBI 4.1.2.3, source rule 19 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:19"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#19" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 20 (OSR legacy ID). -/
def rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:20"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression
    (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1
    .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b")) (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1)
    (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e")
    (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression
    "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.rootExpression
    (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 103489
  description := "RUBI 4.1.2.3, source rule 20 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:20"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#20" "4.16.1"

/-- RUBI 4.1.2.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 22 (OSR legacy ID). -/
def rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion : CalculusRule where
  id := "integration.rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:22"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))
    (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.powerExpression (.app1
    .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))
    (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression
    "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c")
    (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0)),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.var "e")))) (.int 0))]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 103491
  description := "RUBI 4.1.2.3, source rule 22 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:22"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#22" "4.16.1"

/-- The heads `rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.2.3 #24 -/
def rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["g", "e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204154
  description := "RUBI 4.1.2.3 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:24" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#24"

/-- The heads `rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.2.3 #26 -/
def rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["g", "e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.var "p") (.int 2)]
  priority := 204156
  description := "RUBI 4.1.2.3 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:26" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#26"

/-- RUBI 4.1.2.3 #27 -/
def rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "m"))) (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["g", "e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .nint (.var "p"),
    .int (.var "m"),
    .int (.var "n")]
  priority := 204157
  description := "RUBI 4.1.2.3 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:27" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#27"

/-- RUBI 4.1.2.3 #28 -/
def rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.int (-1)))))]
  independent := ["g", "e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .nint (.var "p"),
    .or (.nint (.var "m")) (.nint (.var "n"))]
  priority := 204158
  description := "RUBI 4.1.2.3 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:28" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#28"

/-- RUBI 4.1.2.3 #30 -/
def rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "m") (.var "p"))) (.int (-1)))))]
  independent := ["e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.nint (.var "n"),
    .int (.var "m"),
    .int (.var "p")]
  priority := 204160
  description := "RUBI 4.1.2.3 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:30" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#30"

/-- RUBI 4.1.2.3 #32 -/
def rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["g", "e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.nint (.var "n"),
    .nint (.var "m"),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204162
  description := "RUBI 4.1.2.3 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:32" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#32"

/-- RUBI 4.1.2.3 #33 -/
def rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "m"))) (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["g", "e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .nint (.var "p"),
    .int (.var "m"),
    .int (.var "n")]
  priority := 204163
  description := "RUBI 4.1.2.3 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:33" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#33"

/-- RUBI 4.1.2.3 #34 -/
def rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.int (-1)))))]
  independent := ["g", "e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .nint (.var "p"),
    .or (.nint (.var "m")) (.nint (.var "n"))]
  priority := 204164
  description := "RUBI 4.1.2.3 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:34" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#34"

/-- RUBI 4.1.2.3 #36 -/
def rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "n") (.var "p"))) (.int (-1)))))]
  independent := ["e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.nint (.var "m"),
    .int (.var "n"),
    .int (.var "p")]
  priority := 204166
  description := "RUBI 4.1.2.3 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:36" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#36"

end

end OSR.Rubi
