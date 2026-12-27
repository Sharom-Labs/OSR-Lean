module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm : CalculusRule where
  id := "integration.rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:28"
  x := "x"
  shape := .antideriv
  body := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int (-1)))
  integrals := []
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2)))) (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 1245
  description := "Closed primitive for a product of polynomial powers under source parameter relations."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi01_02_01_03Rule035LinearPowerTimesQuadraticPowerOverLinearRewriting : CalculusRule where
  id := "integration.rubi01_02_01_03Rule035LinearPowerTimesQuadraticPowerOverLinearRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:35"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p"]
  priority := 1252
  description := "Factor the quadratic integrand using the source coefficient relation."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting : CalculusRule where
  id := "integration.rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:36"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int 2))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "m") (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))))))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .int (.var "m"), .gt (.int (0)) (.var "m"), .int (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  priority := 1253
  description := "Integrate a quadratic power or reduce it to the printed residual using its source coefficient and exponent constraints."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#36", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm : CalculusRule where
  id := "integration.rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:37"
  x := "x"
  shape := .antideriv
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (2)))) (.int (-1))))
  integrals := []
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)))))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  priority := 1254
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#37", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:38"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  priority := 1255
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#38", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_02_01_03Rule041LinearPowerTimesLinearTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_03Rule041LinearPowerTimesLinearTimesQuadraticPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  priority := 1258
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:42"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  priority := 1259
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#42", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy : CalculusRule where
  id := "integration.rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "g")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 3450
  description := "RUBI 1.2.1.3 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:6" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#6"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.3 #101 -/
def rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting : CalculusRule where
  id := "integration.rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:101"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c"]
  conditions := []
  priority := 201805
  description := "RUBI 1.2.1.3 #101"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:101" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#101"

/-- RUBI 1.2.1.3 #102 -/
def rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:102"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "b", "c", "p"]
  conditions := [.int (.var "p")]
  priority := 201806
  description := "RUBI 1.2.1.3 #102"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:102" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#102"

/-- RUBI 1.2.1.3 #29 -/
def rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.int 0),
    .eq (.var "m") (.var "p"),
    .int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 201809
  description := "RUBI 1.2.1.3 #29"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:29" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#29"

/-- RUBI 1.2.1.3 #105 -/
def rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction : CalculusRule where
  id := "integration.rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:105"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "g"))) (.var "n"))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "g"))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "e") (.var "n"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x"))) (.int (-1)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "f"))) (.int 0)]
  priority := 201811
  description := "RUBI 1.2.1.3 #105"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:105" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#105"

/-- RUBI 1.2.1.3 #106 -/
def rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction : CalculusRule where
  id := "integration.rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:106"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.var "n"))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.pow (.var "c") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "c") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "e") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x"))) (.int (-1)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))) (.int (-1)))))]
  independent := ["n", "d", "e", "m", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]
  priority := 201812
  description := "RUBI 1.2.1.3 #106"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:106" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#106"

/-- RUBI 1.2.1.3 #107 -/
def rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "n"))) (.pow (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.var "n"))) (.int 3)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.var "n"))) (.int 2))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "n")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "x"))) (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["n", "d", "e", "m", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "n"),
    .eq (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]
  priority := 201813
  description := "RUBI 1.2.1.3 #107"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#107"

/-- RUBI 1.2.1.3 #108 -/
def rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:108"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "n"))) (.pow (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.var "n"))) (.int 3)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 2))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "n")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "e") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "x"))) (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["n", "d", "e", "m", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "n"),
    .eq (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]
  priority := 201814
  description := "RUBI 1.2.1.3 #108"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:108" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#108"

/-- RUBI 1.2.1.3 #110 -/
def rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:110"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["d", "e", "m", "f", "g", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]
  priority := 201819
  description := "RUBI 1.2.1.3 #110"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:110" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#110"

/-- RUBI 1.2.1.3 #111 -/
def rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction : CalculusRule where
  id := "integration.rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:111"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]
  priority := 201820
  description := "RUBI 1.2.1.3 #111"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:111" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#111"

end

end OSR.Rubi
