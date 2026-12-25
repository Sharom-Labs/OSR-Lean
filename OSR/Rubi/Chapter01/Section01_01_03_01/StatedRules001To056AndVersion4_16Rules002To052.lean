module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def rubi01_01_03_01Rule035BinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_03_01Rule035BinomialPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:35"
  shape := .antiderivRec
  x := "x"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p")))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "p")]
  priority := 200996
  description := "Rubi 4.17.3.0 1.1.3.1 #35"
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
open OSR OSR.Calculus Filter Topology

def rubi01_01_03_01Rule047TwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_01Rule047TwoBinomialPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:47"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "p"))]
  independent := ["a1", "a2", "b1", "b2", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0)), .or (.int (.var "p")) (.gt (.var "a1") (.int (0))), .or (.int (.var "p")) (.gt (.var "a2") (.int (0)))]
  priority := 793
  description := "Combine same-power polynomial factors after cancellation of the interior coefficients."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#47", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_03_01Rule056BinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_01Rule056BinomialPowerSubstitution"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:56"
  x := "x"
  shape := .antiderivSubst
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")
  result := .app2 .mul (.int (-1)) (.var "I1")
  integrals := [("I1",.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "q")))) (.var "n")))) (.var "p")) (.pow (.pow (.var "x") (.int (2))) (.int (-1))))]
  substs := [("I1",.app2 .mul (.int (1)) (.pow (.var "x") (.int (-1))))]
  independent := ["a", "b", "d", "n", "p", "q"]
  conditions := [.int (.var "q"), .gt (.int (0)) (.var "q")]
  priority := 802
  description := "Replace a negative power by the inverse-variable substitution."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#56", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_01_03_01Rule001BinomialPowerClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_01Rule001BinomialPowerClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:3"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "a") (.int (-1))))
  independent := ["a", "b", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 3050
  description := "RUBI 1.1.3.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#3"

end

section
open OSR OSR.Calculus Filter Topology

/-- (a + b x^n)^p = x^(n p) (b + a x^(-n))^p under the integral, for n < 0 -/
def rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.gt (.int 0) (.var "n"),
    .int (.var "p")]
  priority := 1400
  description := "(a + b x^n)^p = x^(n p) (b + a x^(-n))^p under the integral, for n < 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:5" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#5"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.1 #6 -/
def rubi01_01_03_01Rule002BinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_01_03_01Rule002BinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 200971
  description := "RUBI 1.1.3.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:6" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#6"

/-- RUBI 1.1.3.1 #12 -/
def rubi01_01_03_01Rule005OneOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01Rule005OneOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 3) (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 3) (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.pow (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200974
  description := "RUBI 1.1.3.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:12" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#12"

/-- RUBI 1.1.3.1 #24 -/
def rubi01_01_03_01Rule029OneOverSqrtBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01Rule029OneOverSqrtBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200991
  description := "RUBI 1.1.3.1 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:24" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#24"

/-- RUBI 1.1.3.1 #37 -/
def rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:37"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x"))))) (.pow (.app2 .mul (.int 2) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200993
  description := "RUBI 1.1.3.1 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:37" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#37"

/-- RUBI 1.1.3.1 #38 -/
def rubi01_01_03_01Rule033BinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_01Rule033BinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:38"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"), .nint (.var "p"), .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))), .ne (.var "a") (.int 0)]
  priority := 200994
  description := "RUBI 1.1.3.1 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:38" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#38"

/-- Rubi 4.17.3.0 1.1.3.1 #36 -/
def rubi01_01_03_01Rule036BinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_01Rule036BinomialPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:36"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .nint (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200997
  description := "Rubi 4.17.3.0 1.1.3.1 #36"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#36"

/-- RUBI 1.1.3.1 #41 -/
def rubi01_01_03_01Rule038BinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_01_03_01Rule038BinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:41"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 200999
  description := "RUBI 1.1.3.1 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:41" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#41"

/-- Rubi 4.17.3.0 1.1.3.1 #39 -/
def rubi01_01_03_01Rule039BinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_01Rule039BinomialPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:39"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p"))) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201000
  description := "Rubi 4.17.3.0 1.1.3.1 #39"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#39"

/-- Rubi 4.17.3.0 1.1.3.1 #39 where `n` is not an odd integer. -/
def rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:39"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p"))) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .or (.or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n"))) (.int (.var "p"))) (.gt (.int 0) (.var "a")),
    .or (.or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n"))) (.int (.var "p"))) (.gt (.var "b") (.int 0))]
  priority := 201000
  description := "Rubi 4.17.3.0 1.1.3.1 #39"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#39"

/-- RUBI 1.1.3.1 #4 -/
def rubi01_01_03_01Rule041BinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_03_01Rule041BinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "p") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201001
  description := "RUBI 1.1.3.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:4" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#4"

/-- RUBI 1.1.3.1 #48 -/
def rubi01_01_03_01Rule050TwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_01Rule050TwoBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "n")),
    .gt (.int 0) (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 201007
  description := "RUBI 1.1.3.1 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:48" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#48"

/-- RUBI 1.1.3.1 #2 -/
def rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "n", "p"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))]
  priority := 201016
  description := "RUBI 1.1.3.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#2"

/-- RUBI 1.1.3.1 #40 -/
def rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:40"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201021
  description := "RUBI 1.1.3.1 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:40" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#40"

/-- RUBI 1.1.3.1 #52 -/
def rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:52"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "q")))) (.var "n")))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "d", "q", "n", "p"]
  conditions := [.int (.var "q"),
    .gt (.int 0) (.var "q"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201024
  description := "RUBI 1.1.3.1 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:52" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#52"

end

end OSR.Rubi
