module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:57"
  x := "x"
  shape := .antiderivSubst
  body := .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))
  result := .app2 .mul (.int (-1)) (.var "I1")
  integrals := [("I1",.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "q"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int (2)))) (.int (-1))))]
  substs := [("I1",.app2 .mul (.int (1)) (.pow (.var "x") (.int (-1))))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)),
    .int (.var "n"),
    .gt (.int (0)) (.var "n"),
    .int (.var "m")]
  priority := 1033
  description := "Replace a negative power by the inverse-variable substitution."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#57", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:55"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.pow (.var "x") (.int (4))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (4))))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (4))))) (.int 2))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1",.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (4))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (4))))) (.int 2)) (.int (-1)))), ("I2",.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (4))))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (4))))) (.int 2))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d"]
  priority := 1031
  description := "Reduce a quartic numerator using the square of a real radical."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#55", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:70"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))
  integrals := [("I1",.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))), ("I2",.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)),
    .or (.eq (.var "m") (.var "n")) (.eq (.var "m") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 1045
  description := "Decompose a weighted algebraic integrand through residual primitives."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#70", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:19"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1))))) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1))))) (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1))))) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1))))) (.int (1))) (.int (0)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  priority := 995
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#19", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:20"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1))))) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1))))) (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1))))) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))))) (.var "p"))))]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))), .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1))))) (.int (1))) (.int (0)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "non2") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a1", "a2", "b1", "b2", "c", "d", "e", "m", "n", "non2", "p"]
  priority := 996
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:24"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (2))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int (1))))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))))) (.pow (.var "x") (.var "n"))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1))) (.int (0)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  priority := 1000
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision : CalculusRule where
  id := "integration.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:24"
  shape := .antiderivRec
  x := "x"
  body := Toolkit.exPowerMTimesBinomialPowerPTimesBinomial
  result := Toolkit.linearRemainderCombinationOfIntegrals "a" "b" "c" "d"
  integrals := Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 480
  description := "RUBI 1.1.3.4: absorb the factor c+d x^n into the binomial power"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:24"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#24"}]}

def rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision : CalculusRule where
  id := "integration.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:19"
  shape := .antiderivRec
  x := "x"
  body := Toolkit.exPowerMTimesBinomialPowerPTimesBinomial
  result := Toolkit.linearRemainderCombinationOfIntegrals "a" "b" "c" "d"
  integrals := Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 995
  description := "RUBI 1.1.3.4: absorb the factor c+d x^n into the binomial power"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#19"}]}

end

section
open OSR OSR.Calculus Filter Topology

def Section01_01_03_04.rubiSourceSection : String := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q"

/-- `Int[(e x)^m/((a + b x^n) (c + d x^n)), x]`, the partial fractions of
`pfPower` with the factor `(e x)^m`. -/
def rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 380
  description := "Partial fractions of (e x)^m/((a + b x^n) (c + d x^n))"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section01_01_03_04.rubiSourceSection}:63" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#63"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3140
  description := "RUBI 1.1.3.4 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#14"

def rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3150
  description := "RUBI 1.1.3.4 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:17" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.4 #49 -/
def rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 11922
  description := "RUBI 1.1.3.4 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:49" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#49"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.4 #29 -/
def rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12107
  description := "RUBI 1.1.3.4 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:29" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#29"

/-- RUBI 1.1.3.4 #28 -/
def rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12162
  description := "RUBI 1.1.3.4 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:28" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#28"

/-- RUBI 1.1.3.4 #27 -/
def rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "d")))) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.var "m") (.int 1))) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "p", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12183
  description := "RUBI 1.1.3.4 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:27" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#27"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.4 #16 -/
def rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.pow (.var "e") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .or (.gt (.var "n") (.int 0)) (.gt (.int 0) (.var "n")),
    .or (.gt (.var "n") (.int 0)) (.gt (.app2 .add (.var "m") (.var "n")) (.int (-1))),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.int 0) (.var "n")),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.app2 .add (.var "m") (.var "n")) (.int (-1))),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 18661
  description := "RUBI 1.1.3.4 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#16"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.4 #9 -/
def rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 19653
  description := "RUBI 1.1.3.4 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:9" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#9"

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology

/-- integration.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy -/
def rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 480
  description := "integration.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:24" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#24"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.4 #15 -/
def rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "c", "d", "e", "m", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "non2") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 5040
  description := "RUBI 1.1.3.4 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:15" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#15"

/-- RUBI 1.1.3.4 #25 -/
def rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))))]
  independent := ["a1", "b1", "a2", "b2", "c", "d", "e", "m", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "non2") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 5050
  description := "RUBI 1.1.3.4 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:25" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#25"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section01_01_03_04.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- x^m/((a + b x^n)(c + d x^n)) in partial fractions -/
def rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 6200
  description := "x^m/((a + b x^n)(c + d x^n)) in partial fractions"
  provenance := Section01_01_03_04.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:45" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#45"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.4 #1 -/
def rubi01_01_03_04Rule001TwoXPowersTimesBinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule001TwoXPowersTimesBinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["e", "m", "b", "n", "p", "c", "d", "q"]
  conditions := [.or (.int (.var "m")) (.gt (.var "e") (.int 0)), .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))), .ne (.var "n") (.int 0)]
  priority := 201193
  description := "RUBI 1.1.3.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:1" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#1"

/-- RUBI 1.1.3.4 #10 -/
def rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q"))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "q"))))]
  independent := ["m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.int (.var "p"),
    .int (.var "q")]
  priority := 201197
  description := "RUBI 1.1.3.4 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:10" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#10"

/-- RUBI 1.1.3.4 #11 -/
def rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:11"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201198
  description := "RUBI 1.1.3.4 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:11" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#11"

/-- RUBI 1.1.3.4 #13 -/
def rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 201200
  description := "RUBI 1.1.3.4 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:13" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#13"

/-- RUBI 1.1.3.4 #18 -/
def rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .or (.gt (.var "n") (.int 0)) (.gt (.int 0) (.var "n")),
    .or (.gt (.var "n") (.int 0)) (.gt (.app2 .add (.var "m") (.var "n")) (.int (-1))),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.int 0) (.var "n")),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.app2 .add (.var "m") (.var "n")) (.int (-1))),
    .or (.nint (.var "p")) (.ge (.var "p") (.int (-1))),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201205
  description := "RUBI 1.1.3.4 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#18"

/-- RUBI 1.1.3.4 #19 -/
def rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.pow (.var "e") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))))]
  independent := ["e", "m", "a1", "b1", "non2", "p", "a2", "b2", "c", "d", "n"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .or (.gt (.var "n") (.int 0)) (.gt (.int 0) (.var "n")),
    .or (.gt (.var "n") (.int 0)) (.gt (.app2 .add (.var "m") (.var "n")) (.int (-1))),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.int 0) (.var "n")),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.app2 .add (.var "m") (.var "n")) (.int (-1))),
    .or (.nint (.var "p")) (.ge (.var "p") (.int (-1))),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "non2") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201206
  description := "RUBI 1.1.3.4 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:19" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#19"

/-- RUBI 1.1.3.4 #44 -/
def rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["e", "m", "a", "b", "n", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ge (.var "m") (.var "n"),
    .ge (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")]
  priority := 201231
  description := "RUBI 1.1.3.4 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:44" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#44"

/-- RUBI 1.1.3.4 #78 -/
def rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:78"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.var "b")) (.app2 .root (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.var "c") (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.int 3) (.int 2))) (.var "b")) (.app2 .root (.var "c") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.var "c") (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.int 3) (.int 2))) (.var "b")) (.app2 .root (.var "c") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.var "b")) (.app2 .root (.var "c") (.int 2))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201236
  description := "RUBI 1.1.3.4 #78"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:78" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#78"

/-- RUBI 1.1.3.4 #79 -/
def rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:79"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.var "b")) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctanh (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.int 3) (.int 2))) (.var "b")) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.int 3) (.int 2))) (.var "b")) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.var "b")) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int 0) (.var "c"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201237
  description := "RUBI 1.1.3.4 #79"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:79" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#79"

/-- RUBI 1.1.3.4 #80 -/
def rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:80"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 4) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 12) (.var "b")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 12) (.var "b")) (.var "c")) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int 8) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.int 4) (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 8) (.var "b")) (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201238
  description := "RUBI 1.1.3.4 #80"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:80" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#80"

/-- RUBI 1.1.3.4 #81 -/
def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:81"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.var "a") (.int 2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.var "a") (.int 2))) (.var "d")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.var "a") (.int 2))) (.var "d")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.var "a") (.int 2))) (.var "d")) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.var "a") (.int 2))) (.var "d")) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.int (-1)))))
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201239
  description := "RUBI 1.1.3.4 #81"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:81" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#81"

/-- RUBI 1.1.3.4 #82 -/
def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:82"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.var "d")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.var "d")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.var "d")) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.var "d")) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.int (-1)))))
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "a"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201240
  description := "RUBI 1.1.3.4 #82"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:82" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#82"

/-- RUBI 1.1.3.4 #83 -/
def rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:83"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 3) (.var "d")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.var "x") (.int 3)))) (.int (-1)))))]
  substs := [("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .defined (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))),
    .ne (.var "c") (.int 0)]
  priority := 201241
  description := "RUBI 1.1.3.4 #83"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:83" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#83"

/-- The heads `rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #84 -/
def rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:84"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "c")) (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3))))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "c")) (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.app2 .mul (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201242
  description := "RUBI 1.1.3.4 #84"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:84" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#84"

/-- RUBI 1.1.3.4 #55 -/
def rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:55"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))]
  independent := ["m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201252
  description := "RUBI 1.1.3.4 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:55" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#55"

/-- RUBI 1.1.3.4 #64 -/
def rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int (-2)),
    .or (.int (.var "q")) (.eq (.var "q") (.int (-3))),
    .or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "q") (.int (-2))) (.eq (.var "q") (.int (-3))),
    .or (.gt (.var "q") (.int (-2))) (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]
  priority := 201261
  description := "RUBI 1.1.3.4 #64"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:64" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#64"

/-- RUBI 1.1.3.4 #69 -/
def rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "mn")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "q")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["m", "a", "b", "n", "p", "c", "d", "mn", "q"]
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .int (.var "q")]
  priority := 201266
  description := "RUBI 1.1.3.4 #69"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:69" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#69"

/-- RUBI 1.1.3.4 #51 -/
def rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1)))))]
  independent := ["n", "a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .or (.eq (.var "n") (.int 2)) (.eq (.var "n") (.int 4)),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201270
  description := "RUBI 1.1.3.4 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:51" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#51"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.4 #67 -/
def rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:67"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "v1") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "v0"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["m", "a", "b", "v0", "v1", "n", "p", "c", "d", "q"]
  conditions := [.int (.var "m"),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 1)),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201265
  description := "RUBI 1.1.3.4 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:67" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#67"

end

end OSR.Rubi
