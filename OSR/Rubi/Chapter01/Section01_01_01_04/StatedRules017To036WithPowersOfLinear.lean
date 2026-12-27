module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_01_01_04Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction : CalculusRule where
  id := "integration.rubi01_01_01_04Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:22"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.var "m")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "d")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int (1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "d")) (.var "f")) (.var "h")) (.var "m")) (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int (1)))))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .gt (.var "m") (.int (0)),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m"]
  priority := 200279
  description := "Rubi 4.17.3.0 1.1.1.4 #22"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#22", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction : CalculusRule where
  id := "integration.rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:24"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3))))) (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (2)))) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (5)))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m"]
  priority := 200281
  description := "Rubi 4.17.3.0 1.1.1.4 #24"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction : CalculusRule where
  id := "integration.rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.pow (.var "b") (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (3))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (2)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.pow (.var "b") (.int (3)))) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (3)))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (3))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (3))) (.pow (.var "a") (.int (2)))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.pow (.var "b") (.int (2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.var "a")) (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .ge (.var "m") (.int (2)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m"]
  priority := 200284
  description := "Rubi 4.17.3.0 1.1.1.4 #27"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction : CalculusRule where
  id := "integration.rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.var "h") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "f")) (.var "h")))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.pow (.var "f") (.int (2)))) (.var "h")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.var "h"))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.pow (.var "f") (.int (2)))) (.var "h")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "f")) (.var "h")) (.int (-1)))) (.var "I3"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))), ("I3", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1)))))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))))]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  priority := 191
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction : CalculusRule where
  id := "integration.rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:35"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.pow (.var "b") (.int (2)))) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "f")) (.var "h")) (.var "m"))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (4)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.var "m")))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .gt (.var "m") (.int (1)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m"]
  priority := 200291
  description := "Rubi 4.17.3.0 1.1.1.4 #35"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_01_01_04Rule020LinearPowerTimesThreeSqrtsOfLinearReduction : CalculusRule where
  id := "integration.rubi01_01_01_04Rule020LinearPowerTimesThreeSqrtsOfLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:20"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.var "d")) (.var "f")) (.var "h")) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m"]
  priority := 200277
  description := "Rubi 4.17.3.0 1.1.1.4 #20"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.4 #17 -/
def rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion : CalculusRule where
  id := "integration.rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "n", "e", "f", "p", "g", "h", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200274
  description := "Rubi 4.17.3.0 1.1.1.4 #17"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#17"

/-- Rubi 4.17.3.0 1.1.1.4 #18 -/
def rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion : CalculusRule where
  id := "integration.rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "f") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["g", "h", "a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200275
  description := "Rubi 4.17.3.0 1.1.1.4 #18"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#18"

/-- Rubi 4.17.3.0 1.1.1.4 #19 -/
def rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion : CalculusRule where
  id := "integration.rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p", "g", "h"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200276
  description := "Rubi 4.17.3.0 1.1.1.4 #19"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#19"

/-- Rubi 4.17.3.0 1.1.1.4 #21 -/
def rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction : CalculusRule where
  id := "integration.rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5)) (.int 0)]
  priority := 200278
  description := "Rubi 4.17.3.0 1.1.1.4 #21"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#21"

/-- Rubi 4.17.3.0 1.1.1.4 #23 -/
def rubi01_01_01_04Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion : CalculusRule where
  id := "integration.rubi01_01_01_04Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "h")) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["e", "f", "g", "h", "a", "b", "c", "d"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200280
  description := "Rubi 4.17.3.0 1.1.1.4 #23"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#23"

/-- Rubi 4.17.3.0 1.1.1.4 #25 -/
def rubi01_01_01_04Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_04Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "h") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200282
  description := "Rubi 4.17.3.0 1.1.1.4 #25"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#25"

/-- Rubi 4.17.3.0 1.1.1.4 #26 -/
def rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion : CalculusRule where
  id := "integration.rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200283
  description := "Rubi 4.17.3.0 1.1.1.4 #26"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#26"

/-- Rubi 4.17.3.0 1.1.1.4 #28 -/
def rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.int (-2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 200285
  description := "Rubi 4.17.3.0 1.1.1.4 #28"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#28"

/-- Rubi 4.17.3.0 1.1.1.4 #29 -/
def rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.int (-2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 200286
  description := "Rubi 4.17.3.0 1.1.1.4 #29"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#29"

/-- Rubi 4.17.3.0 1.1.1.4 #31 -/
def rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200287
  description := "Rubi 4.17.3.0 1.1.1.4 #31"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#31"

/-- Rubi 4.17.3.0 1.1.1.4 #32 -/
def rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion : CalculusRule where
  id := "integration.rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200288
  description := "Rubi 4.17.3.0 1.1.1.4 #32"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#32"

/-- Rubi 4.17.3.0 1.1.1.4 #33 -/
def rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction : CalculusRule where
  id := "integration.rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h"))))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "c", "d", "e", "f", "g", "h"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .ge (.int (-2)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200289
  description := "Rubi 4.17.3.0 1.1.1.4 #33"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#33"

/-- Rubi 4.17.3.0 1.1.1.4 #36 -/
def rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion : CalculusRule where
  id := "integration.rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "a", "b", "e", "f", "g", "h"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200292
  description := "Rubi 4.17.3.0 1.1.1.4 #36"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#36"

end

end OSR.Rubi
