module

public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To050AndVersion4_16Rules001To042
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules001To025ByReduction
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f")))) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "h"))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))) (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "n", "p", "m"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int 0)]
  priority := 12120
  description := "RUBI 1.1.1.4 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:10" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#10"

/-- integration.rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "m")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.app2 .mul (.var "h") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "m")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)))))))) (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "n", "p", "m"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
    .int (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int 0)]
  priority := 12177
  description := "RUBI 1.1.1.4 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:12" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#12"

/-- integration.rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 9501
  description := "RUBI 1.1.1.4 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:16" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#16"

/-- integration.rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1))))) (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12155
  description := "RUBI 1.1.1.4 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:8" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#8"

/-- rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction with NeQ[Multiply[Power[b, 2], Power[d, 2], Add[m, n, 2], Add[m, n, 3]], 0] (numerically checked) -/
def rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2))) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0)]
  priority := 9031
  description := "rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction with NeQ[Multiply[Power[b, 2], Power[d, 2], Add[m, n, 2], Add[m, n, 3]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:6" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#6"

/-- rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction with NeQ[Multiply[b, d, Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], Add[m, 1], Add[n, 1]], 0] (numerically checked) -/
def rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "d")) (.var "e")) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2))) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)))))) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2))) (.var "f")) (.var "h")) (.app2 .add (.app2 .add (.int 2) (.app2 .mul (.int 3) (.var "n"))) (.pow (.var "n") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "h")) (.app2 .add (.app2 .add (.int 2) (.app2 .mul (.int 3) (.var "m"))) (.pow (.var "m") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.int 6) (.pow (.var "m") (.int 2))) (.app2 .mul (.int 5) (.var "n"))) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 5))))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9063
  description := "rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction with NeQ[Multiply[b, d, Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], Add[m, 1], Add[n, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:3" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#3"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.conditions rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body
    rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body →
      (q < 0 → env "e" + env "f" * w ≠ 0) ∧ env "a" + env "b" * w ≠ 0 ∧ env "c" + env "d" *
          w ≠ 0 := by
    intro w h
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp] at *
    try tauto
  · simp only [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result) = fun w => (env "b" * env "g" - env "a" * env "h") *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w +
            -(env "d" * env "g" - env "c" * env "h") * (env "b" * env "c" - env "a" * env "d")⁻¹ *
            Φ "I2" w := by
      funext w
      simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨-, hA0, hC0⟩ := h0
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize (env "e" + env "f" * t) ^ q = Q
    field_simp
    ring

theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.conditions rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body
    rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp] at h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body →
      (q < 0 → env "e" + env "f" * w ≠ 0) ∧ env "a" + env "b" * w ≠ 0 ∧ env "c" + env "d" *
          w ≠ 0 := by
    intro w h
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, Toolkit.intValue_complex_neg_one] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp] at *
    try tauto
  · simp only [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result) = fun w => (env "b" * env "g" - env "a" * env "h") *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w +
            -(env "d" * env "g" - env "c" * env "h") * (env "b" * env "c" - env "a" * env "d")⁻¹ *
            Φ "I2" w := by
      funext w
      simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨-, hA0, hC0⟩ := h0
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize (env "e" + env "f" * t) ^ q = Q
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.body rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hen, hep, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  try simp only [hem] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2, hem]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, hc2, hem, hqm2, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc2, hem, hqm2, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [DerivativeLaws.real, rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hem, hqm2, hen, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hqm2, hen, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, eval, derivativeExpr, hm1, hm11, hem, hqm2, hen, hqn2, hep, hqp2, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℝ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℝ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "b" * t)) ^ (km + 1) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try generalize (env "a" + (env "b" * t)) ^ (km) = P0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn := by
      rcases lt_or_ge (kn) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "c" + (env "d" * t)) ^ (kn + 1) = (env "c" + (env "d" * t)) ^ (kn) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "c" + (env "d" * t))) (kn) 1 hz1
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this]
    try generalize (env "c" + (env "d" * t)) ^ (kn) = P1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize (env "e" + (env "f" * t)) ^ (kp) = P2
    try casesm* _ ∧ _
    try field_simp
    try ring

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.body rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.complex.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kn : ℂ)) = some (-1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-1 : ℂ)) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kn : ℂ)) = some (1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (1 : ℂ)) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kn : ℂ)) = some (-2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-2 : ℂ)) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kn : ℂ)) = some (2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (2 : ℂ)) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 1) = some (kn - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 2) = some (kn - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.complex.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.complex.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.complex.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.complex.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : FieldInterpretation.complex.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kp : ℂ)) = some (-1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-1 : ℂ)) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kp : ℂ)) = some (1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (1 : ℂ)) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kp : ℂ)) = some (-2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-2 : ℂ)) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kp : ℂ)) = some (2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (2 : ℂ)) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 1) = some (kp - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 2) = some (kp - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.complex.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.complex.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.complex.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.complex.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hem, Complex.ext_iff] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hen, hep, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  try simp only [hem] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2, hem]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, hc2, hem, hqm2, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc2, hem, hqm2, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [DerivativeLaws.complex, rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hem, hqm2, hen, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hqm2, hen, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, eval, derivativeExpr, hm1, hm11, hem, hqm2, hen, hqn2, hep, hqp2, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℂ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℂ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "b" * t)) ^ (km + 1) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try generalize (env "a" + (env "b" * t)) ^ (km) = P0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn := by
      rcases lt_or_ge (kn) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "c" + (env "d" * t)) ^ (kn + 1) = (env "c" + (env "d" * t)) ^ (kn) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "c" + (env "d" * t))) (kn) 1 hz1
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this]
    try generalize (env "c" + (env "d" * t)) ^ (kn) = P1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize (env "e" + (env "f" * t)) ^ (kp) = P2
    try casesm* _ ∧ _
    try field_simp
    try ring

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.body rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int (-1)))) (rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbm0gt : 0 < km := by
    have h := hcs (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hen, hep, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  have hc1 := hcs (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc3
  try simp only [hem, hen, hep] at hc1 hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hc3, hem, hen, hep]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, hc1, hc3, hem, hen, hqn2, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc1, hc3, hem, hen, hqn2, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [DerivativeLaws.real, rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hem, hqm1, hen, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hqm1, hen, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, eval, derivativeExpr, hm1, hm11, hem, hqm1, hen, hqn2, hep, hqp2, FieldInterpretation.toInt?_cast]
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℝ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℝ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km + -1 := by
      exact Or.inr (by omega)
    try rw [show (env "a" + (env "b" * t)) ^ (km) = (env "a" + (env "b" * t)) ^ (km + -1) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km + -1) 1 hz0
      rwa [show km + -1 + ((1 : ℕ) : ℤ) = km by push_cast; ring] at this]
    try generalize (env "a" + (env "b" * t)) ^ (km + -1) = P0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn := by
      rcases lt_or_ge (kn) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "c" + (env "d" * t)) ^ (kn + 1) = (env "c" + (env "d" * t)) ^ (kn) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "c" + (env "d" * t))) (kn) 1 hz1
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this]
    try generalize (env "c" + (env "d" * t)) ^ (kn) = P1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize (env "e" + (env "f" * t)) ^ (kp) = P2
    try casesm* _ ∧ _
    try field_simp
    try ring

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.body rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int (-1)))) (rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.complex.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kn : ℂ)) = some (-1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-1 : ℂ)) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kn : ℂ)) = some (1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (1 : ℂ)) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kn : ℂ)) = some (-2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-2 : ℂ)) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kn : ℂ)) = some (2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (2 : ℂ)) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 1) = some (kn - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 2) = some (kn - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.complex.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.complex.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.complex.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.complex.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : FieldInterpretation.complex.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kp : ℂ)) = some (-1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-1 : ℂ)) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kp : ℂ)) = some (1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (1 : ℂ)) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kp : ℂ)) = some (-2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-2 : ℂ)) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kp : ℂ)) = some (2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (2 : ℂ)) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 1) = some (kp - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 2) = some (kp - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.complex.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.complex.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.complex.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.complex.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbm0gt : 0 < km := by
    have h := hcs (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hem, Complex.ext_iff] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hen, hep, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  have hc1 := hcs (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc3
  try simp only [hem, hen, hep] at hc1 hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hc3, hem, hen, hep]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, hc1, hc3, hem, hen, hqn2, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc1, hc3, hem, hen, hqn2, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [DerivativeLaws.complex, rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hem, hqm1, hen, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hqm1, hen, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, eval, derivativeExpr, hm1, hm11, hem, hqm1, hen, hqn2, hep, hqp2, FieldInterpretation.toInt?_cast]
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℂ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℂ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km + -1 := by
      exact Or.inr (by omega)
    try rw [show (env "a" + (env "b" * t)) ^ (km) = (env "a" + (env "b" * t)) ^ (km + -1) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km + -1) 1 hz0
      rwa [show km + -1 + ((1 : ℕ) : ℤ) = km by push_cast; ring] at this]
    try generalize (env "a" + (env "b" * t)) ^ (km + -1) = P0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn := by
      rcases lt_or_ge (kn) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "c" + (env "d" * t)) ^ (kn + 1) = (env "c" + (env "d" * t)) ^ (kn) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "c" + (env "d" * t))) (kn) 1 hz1
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this]
    try generalize (env "c" + (env "d" * t)) ^ (kn) = P1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize (env "e" + (env "f" * t)) ^ (kp) = P2
    try casesm* _ ∧ _
    try field_simp
    try ring

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.body rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hem] at h
    exact_mod_cast h
  have hbn0gt : 0 < kn := by
    have h := hcs (.gt (.var "n") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hen] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hen, hep, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc3
  try simp only [hem] at hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc3, hem]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, hc3, hem, hqm2, hen, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc3, hem, hqm2, hen, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [DerivativeLaws.real, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hem, hqm2, hen, hqn1, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hqm2, hen, hqn1, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, eval, derivativeExpr, hm1, hm11, hem, hqm2, hen, hqn1, hep, hqp2, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℝ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℝ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqnp00 : (kn : ℝ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    try have hqnp10 : (kn : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try have hqnp20 : (kn : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kn + 2 ≠ 0 by omega)
    try have hqnp30 : (kn : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kn + 3 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "b" * t)) ^ (km + 1) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try generalize (env "a" + (env "b" * t)) ^ (km) = P0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn + -1 := by
      exact Or.inr (by omega)
    try rw [show (env "c" + (env "d" * t)) ^ (kn) = (env "c" + (env "d" * t)) ^ (kn + -1) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "c" + (env "d" * t))) (kn + -1) 1 hz1
      rwa [show kn + -1 + ((1 : ℕ) : ℤ) = kn by push_cast; ring] at this]
    try generalize (env "c" + (env "d" * t)) ^ (kn + -1) = P1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize (env "e" + (env "f" * t)) ^ (kp) = P2
    try casesm* _ ∧ _
    try field_simp
    try ring

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.body rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.complex.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kn : ℂ)) = some (-1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-1 : ℂ)) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kn : ℂ)) = some (1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (1 : ℂ)) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kn : ℂ)) = some (-2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-2 : ℂ)) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kn : ℂ)) = some (2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (2 : ℂ)) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 1) = some (kn - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 2) = some (kn - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.complex.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.complex.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.complex.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.complex.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : FieldInterpretation.complex.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kp : ℂ)) = some (-1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-1 : ℂ)) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kp : ℂ)) = some (1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (1 : ℂ)) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kp : ℂ)) = some (-2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-2 : ℂ)) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kp : ℂ)) = some (2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (2 : ℂ)) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 1) = some (kp - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 2) = some (kp - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.complex.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.complex.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.complex.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.complex.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hem, Complex.ext_iff] at h
    exact_mod_cast h
  have hbn0gt : 0 < kn := by
    have h := hcs (.gt (.var "n") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hen, Complex.ext_iff] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hen, hep, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc3
  try simp only [hem] at hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc3, hem]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, hc3, hem, hqm2, hen, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc3, hem, hqm2, hen, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [DerivativeLaws.complex, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hem, hqm2, hen, hqn1, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, Defined, eval, hem, hqm2, hen, hqn1, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega)) <;> simp_all
  · simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, eval, derivativeExpr, hm1, hm11, hem, hqm2, hen, hqn1, hep, hqp2, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℂ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℂ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqnp00 : (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    try have hqnp10 : (kn : ℂ) + 1 ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try have hqnp20 : (kn : ℂ) + 2 ≠ 0 := by exact_mod_cast (show kn + 2 ≠ 0 by omega)
    try have hqnp30 : (kn : ℂ) + 3 ≠ 0 := by exact_mod_cast (show kn + 3 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "b" * t)) ^ (km + 1) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try generalize (env "a" + (env "b" * t)) ^ (km) = P0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn + -1 := by
      exact Or.inr (by omega)
    try rw [show (env "c" + (env "d" * t)) ^ (kn) = (env "c" + (env "d" * t)) ^ (kn + -1) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "c" + (env "d" * t))) (kn + -1) 1 hz1
      rwa [show kn + -1 + ((1 : ℕ) : ℤ) = kn by push_cast; ring] at this]
    try generalize (env "c" + (env "d" * t)) ^ (kn + -1) = P1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize (env "e" + (env "f" * t)) ^ (kp) = P2
    try casesm* _ ∧ _
    try field_simp
    try ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.4 #6** (two linear factors times powers) with `b² d² (m + n + 2)(m + n + 3) ≠ 0`. -/
theorem rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  intro env hc t hF
  have hD : env "b" ^ 2 * env "d" ^ 2 * (env "m" + env "n" + 2) * (env "m" + env "n" + 3) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkm : I.toInt? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm, hkn] at h
  have h_m : env "m" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have h_n : env "n" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have e1 : I.toInt? (env "m" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body →
      (j < 0 → ¬env "a" + env "b" * w = 0) ∧ (k < 0 → ¬env "c" + env "d" * w = 0) := by
    intro w h
    simpa [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm, hkn] using h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, hkm, hkn] using hBody w hw
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm, hkn, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    first | exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, by simpa [Toolkit.toInt_two] using hD⟩
  · simp only [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hA, hC⟩ := hBody t hF.self_of_nhds
    have hA0 : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hA h)
      · exact Or.inr (by omega)
    have hC0 : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hC h)
      · exact Or.inr (by omega)
    have hA1 : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      rcases hA0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hC1 : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hC0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t) ^ j * (env "c" + env "d" * t) ^ k) t := by
      convert hΦ using 1
      simp [eval, hkm, hkn]
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body =
        (env "a" + env "b" * t) ^ j * (env "c" + env "d" * t) ^ k * (env "e" + env "f" * t) * (env "g" + env "h" * t) := by
      simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, eval, hkm, hkn]
    set W := (env "b" ^ 2 * env "d" ^ 2 * (env "m" + env "n" + 2) * (env "m" + env "n" + 3))⁻¹ with hW_def
    have hWW : env "b" ^ 2 * env "d" ^ 2 * (env "m" + env "n" + 2) * (env "m" + env "n" + 3) * W = 1 := by
      rw [hW_def]; exact mul_inv_cancel₀ hD
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result) =
        fun w => ((-1 * (env "a" * env "d" * env "f" * env "h" * (env "n" + 2) + env "b" * env "c" * env "f" * env "h" * (env "m" + 2) + -1 * env "b" * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + env "n" + 3))) + (env "b" * env "d" * env "f" * env "h" * (env "m" + env "n" + 2)) * w) * (env "a" + env "b" * w) ^ (j + 1) * (env "c" + env "d" * w) ^ (k + 1) * W +
          (env "a" ^ 2 * env "d" ^ 2 * env "f" * env "h" * (env "n" + 1) * (env "n" + 2) + env "a" * env "b" * env "d" * (env "n" + 1) * (2 * env "c" * env "f" * env "h" * (env "m" + 1) + -1 * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + env "n" + 3)) + env "b" ^ 2 * (env "c" ^ 2 * env "f" * env "h" * (env "m" + 1) * (env "m" + 2) + -1 * env "c" * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + 1) * (env "m" + env "n" + 3) + env "d" ^ 2 * env "e" * env "g" * (env "m" + env "n" + 2) * (env "m" + env "n" + 3))) * W * Φ "I1" w := by
      funext w
      simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, eval, assignmentWithIntegralValues, hkm, hkn, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hP : HasDerivAt (fun w => (-1 * (env "a" * env "d" * env "f" * env "h" * (env "n" + 2) + env "b" * env "c" * env "f" * env "h" * (env "m" + 2) + -1 * env "b" * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + env "n" + 3))) + (env "b" * env "d" * env "f" * env "h" * (env "m" + env "n" + 2)) * w) ((env "b" * env "d" * env "f" * env "h" * (env "m" + env "n" + 2)) * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hAd : HasDerivAt (fun w => env "a" + env "b" * w) (env "b" * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hCd : HasDerivAt (fun w => env "c" + env "d" * w) (env "d" * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hA1) hAd
    have hCp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hC1) hCd
    refine ((((hP.mul hAp).mul hCp).mul_const W).add (hΦ'.const_mul ((env "a" ^ 2 * env "d" ^ 2 * env "f" * env "h" * (env "n" + 1) * (env "n" + 2) + env "a" * env "b" * env "d" * (env "n" + 1) * (2 * env "c" * env "f" * env "h" * (env "m" + 1) + -1 * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + env "n" + 3)) + env "b" ^ 2 * (env "c" ^ 2 * env "f" * env "h" * (env "m" + 1) * (env "m" + 2) + -1 * env "c" * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + 1) * (env "m" + env "n" + 3) + env "d" ^ 2 * env "e" * env "g" * (env "m" + env "n" + 2) * (env "m" + env "n" + 3))) * W))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hC0]
    generalize (env "a" + env "b" * t) ^ j = Am
    generalize (env "c" + env "d" * t) ^ k = Cn
    clear_value W
    simp only [h_m, h_n] at hWW ⊢
    push_cast
    linear_combination (Am * Cn * (env "e" + env "f" * t) * (env "g" + env "h" * t)) * hWW

theorem rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.Holds .real := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.Holds .complex := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.4 #3** with `b d (b c - a d)² (m + 1)(n + 1) ≠ 0`. -/
theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  intro env hc t hF
  have hD : ((((env "b" * env "d") * ((env "b" * env "c") + (((-1) * env "a") * env "d")) ^ 2) * (env "m" + 1)) * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkm : I.toInt? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm, hkn] at h
  have h_m : env "m" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have h_n : env "n" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have e1 : I.toInt? (env "m" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body →
      (j < 0 → ¬(env "a" + env "b" * w) = 0) ∧ (k < 0 → ¬(env "c" + env "d" * w) = 0) := by
    intro w h
    simpa [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm, hkn] using h
  have hD' : ¬((((env "b" * env "d") * ((env "b" * env "c") + (((-1) * env "a") * env "d")) ^ 2) * (env "m" + 1)) * (env "n" + 1)) = 0 := hD
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, hkm, hkn, e1, e2]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    have g1 : j + 1 < 0 → ¬(env "a" + env "b" * w) = 0 := fun h => h1 (by omega)
    have g2 : k + 1 < 0 → ¬(env "c" + env "d" * w) = 0 := fun h => h2 (by omega)
    simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm, hkn, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    first | exact ⟨⟨⟨hD', g1⟩, g2⟩, hD'⟩ | exact ⟨⟨⟨by simpa using hD', g1⟩, g2⟩, by simpa using hD'⟩ | (trace_state; sorry)
  · simp only [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hA, hC⟩ := hBody t hF.self_of_nhds
    have hA0 : (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hA h)
      · exact Or.inr (by omega)
    have hC0 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hC h)
      · exact Or.inr (by omega)
    have hA1 : (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      rcases hA0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hC1 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hC0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t) ^ (j + 1) * (env "c" + env "d" * t) ^ (k + 1)) t := by
      convert hΦ using 1
      simp [eval, hkm, hkn, e1, e2]
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body =
        (env "a" + env "b" * t) ^ j * (env "c" + env "d" * t) ^ k * (env "e" + env "f" * t) * (env "g" + env "h" * t) := by
      simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, eval, hkm, hkn]
    set W := (((((env "b" * env "d") * ((env "b" * env "c") + (((-1) * env "a") * env "d")) ^ 2) * (env "m" + 1)) * (env "n" + 1)))⁻¹ with hW_def
    have hWW : ((((env "b" * env "d") * ((env "b" * env "c") + (((-1) * env "a") * env "d")) ^ 2) * (env "m" + 1)) * (env "n" + 1)) * W = 1 := by
      rw [hW_def]; exact mul_inv_cancel₀ hD
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result) =
        fun w => ((((((((env "b" ^ 2 * env "c") * env "d") * env "e") * env "g") * (env "n" + 1)) + (((((env "a" ^ 2 * env "c") * env "d") * env "f") * env "h") * (env "n" + 1))) + ((env "a" * env "b") * (((((env "d" ^ 2 * env "e") * env "g") * (env "m" + 1)) + (((env "c" ^ 2 * env "f") * env "h") * (env "m" + 1))) + (((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * ((env "m" + env "n") + 2))))) + ((((((env "a" ^ 2 * env "d" ^ 2) * env "f") * env "h") * (env "n" + 1)) + ((((((-1) * env "a") * env "b") * env "d" ^ 2) * ((env "f" * env "g") + (env "e" * env "h"))) * (env "n" + 1))) + (env "b" ^ 2 * (((((env "c" ^ 2 * env "f") * env "h") * (env "m" + 1)) + (((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * (env "m" + 1))) + (((env "d" ^ 2 * env "e") * env "g") * ((env "m" + env "n") + 2))))) * w) * W * (env "a" + env "b" * w) ^ (j + 1) * (env "c" + env "d" * w) ^ (k + 1) +
          -1 * ((((((env "a" ^ 2 * env "d" ^ 2) * env "f") * env "h") * ((2 + (3 * env "n")) + env "n" ^ 2)) + ((((env "a" * env "b") * env "d") * (env "n" + 1)) * (((((2 * env "c") * env "f") * env "h") * (env "m" + 1)) + ((((-1) * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * ((env "m" + env "n") + 3))))) + (env "b" ^ 2 * (((((env "c" ^ 2 * env "f") * env "h") * ((2 + (3 * env "m")) + env "m" ^ 2)) + ((((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * (env "m" + 1)) * ((env "m" + env "n") + 3))) + (((env "d" ^ 2 * env "e") * env "g") * ((((6 + env "m" ^ 2) + (5 * env "n")) + env "n" ^ 2) + (env "m" * ((2 * env "n") + 5))))))) * W * Φ "I1" w := by
      funext w
      simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, eval, assignmentWithIntegralValues, hkm, hkn, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hP : HasDerivAt (fun w => (((((((env "b" ^ 2 * env "c") * env "d") * env "e") * env "g") * (env "n" + 1)) + (((((env "a" ^ 2 * env "c") * env "d") * env "f") * env "h") * (env "n" + 1))) + ((env "a" * env "b") * (((((env "d" ^ 2 * env "e") * env "g") * (env "m" + 1)) + (((env "c" ^ 2 * env "f") * env "h") * (env "m" + 1))) + (((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * ((env "m" + env "n") + 2))))) + ((((((env "a" ^ 2 * env "d" ^ 2) * env "f") * env "h") * (env "n" + 1)) + ((((((-1) * env "a") * env "b") * env "d" ^ 2) * ((env "f" * env "g") + (env "e" * env "h"))) * (env "n" + 1))) + (env "b" ^ 2 * (((((env "c" ^ 2 * env "f") * env "h") * (env "m" + 1)) + (((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * (env "m" + 1))) + (((env "d" ^ 2 * env "e") * env "g") * ((env "m" + env "n") + 2))))) * w) (((((((env "a" ^ 2 * env "d" ^ 2) * env "f") * env "h") * (env "n" + 1)) + ((((((-1) * env "a") * env "b") * env "d" ^ 2) * ((env "f" * env "g") + (env "e" * env "h"))) * (env "n" + 1))) + (env "b" ^ 2 * (((((env "c" ^ 2 * env "f") * env "h") * (env "m" + 1)) + (((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * (env "m" + 1))) + (((env "d" ^ 2 * env "e") * env "g") * ((env "m" + env "n") + 2))))) * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w)) (env "b" * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hCd : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d" * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hA1) hAd
    have hCp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hC1) hCd
    refine ((((hP.mul_const W).mul hAp).mul hCp).add (hΦ'.const_mul (-1 * ((((((env "a" ^ 2 * env "d" ^ 2) * env "f") * env "h") * ((2 + (3 * env "n")) + env "n" ^ 2)) + ((((env "a" * env "b") * env "d") * (env "n" + 1)) * (((((2 * env "c") * env "f") * env "h") * (env "m" + 1)) + ((((-1) * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * ((env "m" + env "n") + 3))))) + (env "b" ^ 2 * (((((env "c" ^ 2 * env "f") * env "h") * ((2 + (3 * env "m")) + env "m" ^ 2)) + ((((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * (env "m" + 1)) * ((env "m" + env "n") + 3))) + (((env "d" ^ 2 * env "e") * env "g") * ((((6 + env "m" ^ 2) + (5 * env "n")) + env "n" ^ 2) + (env "m" * ((2 * env "n") + 5))))))) * W))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hC0]
    generalize (env "a" + env "b" * t) ^ j = Am
    generalize (env "c" + env "d" * t) ^ k = Cn
    clear_value W
    simp only [h_m, h_n] at hWW ⊢
    push_cast
    linear_combination (Am * Cn * (env "e" + env "f" * t) * (env "g" + env "h" * t)) * hWW

theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.Holds .real := rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.Holds .complex := rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (c + d x)^n (e + f x)^p (g + h x)/(a + b x), split, when b ≠ 0 -/
def rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))), ("I2", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "n", "p"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 9101
  description := "∫ (c + d x)^n (e + f x)^p (g + h x)/(a + b x), split, when b ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:17" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.conditions rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.body rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.result rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, Defined, eval, hk_n, hk_p] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, hN0] at hw ⊢
    first | done | exact hw | tauto | (trace_state; sorry)
  · simp only [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.result) =
        fun w => (((env "h" * (env "b")⁻¹) * Φ "I1" w) + ((((env "b" * env "g") + (((-1) * env "a") * env "h")) * (env "b")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p]
    first | (field_simp; ring) | (trace_state; sorry)

theorem rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.Holds .real := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.Holds .complex := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.4 #24 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction_not_holds_real : ¬rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction h (by simp [rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #7: rewriting as the same integral. -/
theorem rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.conditions
      rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.body rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.result
      rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_real : rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_complex : rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1114r9` with the conditions `b ≠ 0` and `b e - a f ≠ 0`. -/
def rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "b") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #9: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.result
      rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, ho1, hi1, hi2, hi3, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize P.pow (a + b * t) m = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * e + -(a * f) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1114r13` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "m") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "d") (.int 0), .ne
      (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #13: lowering `m` by 1. -/
theorem rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.result
      rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hn1, hi1, hi2, hi3, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1114r11` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #11: raising `m` by 1. -/
theorem rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.result
      rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hi1, hi2, hi3, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : b * e + -(a * f) = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1114r27` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m - 1 ≠ 0`. -/
def rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction with
    id := rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .ge (.var "m") (.int 2)] ++ [.ne (.var "d") (.int 0), .ne
      (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var
      "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #27: lowering `m` by 3. -/
theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.body
        rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.result
      rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, -, hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-3)) = P.pow (a + b * t) m / (a + b * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-2)) = W1 at *
  generalize P.pow (a + b * t) (m + (-3)) = W2 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : 2 * m + -1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion
  _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReduction _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction
  _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #16: `(g + h x) / ((a + b x) (c + d x))` in partial fractions. -/
theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body
      rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hE, hD⟩ := hF
  have hAC (x : 𝕜) (h : (a + b * x ≠ 0 ∧ c + d * x ≠ 0) ∨
      P.powDefined ((a + b * x) * (c + d * x)) (-1)) : a + b * x ≠ 0 ∧ c + d * x ≠ 0 :=
    h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC t hD.self_of_nhds
  refine ⟨⟨⟨hE, hD.mono fun x h => Or.inl (hAC x h).1⟩, hE, hD.mono fun x h =>
    Or.inl (hAC x h).2⟩, fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize hs : b * c + -(a * d) = s at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hs hz hw
  ring

theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #10: raising the exponent of `a + b x`. -/
theorem rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.body
      rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hm, hs0⟩, hr0⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have hEi := hE.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hAi, hC⟩, hE⟩, fun Φ h1 => ⟨⟨⟨⟨hAi, hCi⟩, hEi⟩, Or.inl ⟨⟨hm, hs0⟩, hr0⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine_pow_div hAi.self_of_nhds).const_mul _).mul
    (K.hasDerivAt_affine_pow_div hCi.self_of_nhds)).mul (K.hasDerivAt_affine_pow_div hEi.self_of_nhds)).mul_const
      _).add
    (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hA0, K.pow_add_one n hC0, K.pow_add_one p hE0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  generalize P.pow (e + f * t) p = W
  generalize hs : b * c + -(a * d) = s at *
  generalize hr : b * e + -(a * f) = r at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  generalize hy : e + f * t = y at hE0 ⊢
  field_simp
  subst hs hr hz hw hy
  ring

theorem rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #12: lowering the exponent of `a + b x`. -/
theorem rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.body
      rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hd, hf⟩, hs0⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x h => K.defined_add_one h
  have hEi := hE.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hA.mono fun x h => K.defined_add_neg_one h, hC⟩, hE⟩,
    fun Φ h1 => ⟨⟨⟨⟨hA, hCi⟩, hEi⟩, Or.inl ⟨⟨hd, hf⟩, hs0⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine_pow_div hA.self_of_nhds).const_mul _).mul
    (K.hasDerivAt_affine_pow_div hCi.self_of_nhds)).mul (K.hasDerivAt_affine_pow_div hEi.self_of_nhds)).mul_const
      _).add
    (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one m hA0, K.pow_add_one n hC0, K.pow_add_one p hE0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  generalize P.pow (e + f * t) p = W
  generalize hs : m + n + p + 2 = s at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  generalize hy : e + f * t = y at hE0 ⊢
  field_simp
  subst hs hz hw hy
  ring

theorem rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #8: raising the exponent of `a + b x` and lowering that of `c + d x`. -/
theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.body
      rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hb, hr0⟩, hm⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hEi := hE.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hAi, hC.mono fun x h => K.defined_add_neg_one h⟩, hE⟩,
    fun Φ h1 => ⟨⟨⟨⟨hAi, hC⟩, hEi⟩, Or.inl ⟨⟨hb, hr0⟩, hm⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine_pow_div hAi.self_of_nhds).const_mul _).mul
    (K.hasDerivAt_affine_pow_div hC.self_of_nhds)).mul (K.hasDerivAt_affine_pow_div hEi.self_of_nhds)).mul_const
      _).add
    (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hA0, K.pow_add_neg_one n hC0, K.pow_add_one p hE0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  generalize P.pow (e + f * t) p = W
  generalize hr : b * e + -(a * f) = r at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  generalize hy : e + f * t = y at hE0 ⊢
  field_simp
  subst hr hz hw hy
  ring

theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #3: raising the exponents of `a + b x` and `c + d x`. -/
theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body
      rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hk⟩ := hcs
  obtain ⟨⟨⟨⟨hb, hd⟩, hs0⟩, hm⟩, hn⟩ := id hk
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨hAi, hCi⟩, fun Φ h1 => ⟨⟨⟨⟨Or.inl hk, hAi⟩, hCi⟩, Or.inl hk⟩, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).mul_const _).mul
    (K.hasDerivAt_affine_pow_div hAi.self_of_nhds)).mul (K.hasDerivAt_affine_pow_div hCi.self_of_nhds)).add
      (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hA0, K.pow_add_one n hC0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  have hs1 : b * c + -(a * d) ≠ 0 := fun h => hs0 (by rw [h]; ring)
  generalize hs : b * c + -(a * d) = s at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hs hz hw
  ring

theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.1.4 #4: raising the exponent of `a + b x` by two. -/
theorem rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.conditions
      rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.body
      rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.result rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hm, hb, hn, hs0⟩ := hcs
  have hk := And.intro (And.intro (And.intro (pow_ne_zero 2 hb) (pow_ne_zero 2 hs0)) hm) hn
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨hA.mono fun x h => K.defined_add_two h, hC⟩,
    fun Φ h1 => ⟨⟨⟨⟨Or.inl hk, hAi⟩, hCi⟩, Or.inl (pow_ne_zero 2 hb), Or.inl hk⟩, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).mul_const _).mul
    (K.hasDerivAt_affine_pow_div hAi.self_of_nhds)).mul (K.hasDerivAt_affine_pow_div hCi.self_of_nhds)).add
      (h1.const_mul _)).congr_deriv ?_
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [Pi.mul_apply, e3]
  rw [K.pow_add_one m hA0, K.pow_add_two m hA0, K.pow_add_one n hC0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  generalize hs : b * c + -(a * d) = s at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hs hz hw
  ring

theorem rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_real : rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_complex : rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .complex :=
  rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

theorem rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.conditions rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.body rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.result rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 3)) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 3))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 4)))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))))))) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.integrals.head!.2) (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1))))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, Defined, eval, hem, hen, FieldInterpretation.toInt?_cast] at h0
  obtain ⟨hpa, hpb⟩ := h0
  have hcm := hcs (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction])
  have hcb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction])
  have hcn := hcs (.ne (.app2 .add (.var "m") (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction])
  have hcd := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction])
  simp [Condition.Holds, Defined, eval, h2] at hcm hcb hcn hcd
  have hc2 := And.intro (And.intro (And.intro hcb hcd) hcm) hcn
  clear hcm hcb hcn hcd
  try simp only [hem] at hc2
  have hpa1 : km + 1 < 0 → ¬env "a" + env "b" * t = 0 := fun h => hpa (by omega)
  have hpa2 : km + 2 < 0 → ¬env "a" + env "b" * t = 0 := fun h => hpa (by omega)
  have hpb1 : kn + 1 < 0 → ¬env "c" + env "d" * t = 0 := fun h => hpb (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, h2, hc2, hem]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, h2, hc2, hem, hqm2, hen, hqn2]
    exact ⟨(lt_or_ge (km + 1) 0).imp hpa1 id, (lt_or_ge (kn + 1) 0).imp hpb1 id⟩
  · simp [Defined, eval, hm1, h2, hc2, hem, hqm2, hen, hqn2]
    exact ⟨hpa1, hpb1⟩
  · simp [DerivativeLaws.real, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, eval, IsDifferentiable, Expr.varList, hem, hqm4, hen, FieldInterpretation.toInt?_cast]
    exact ⟨(lt_or_ge (km + 2) 0).imp hpa2 id, (lt_or_ge kn 0).imp hpb id⟩
  · simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, Defined, eval, hem, hqm4, hen, FieldInterpretation.toInt?_cast]
    exact ⟨hpa2, hpb⟩
  · simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, eval, derivativeExpr, hm1, h2, hm11, hn3, hn21, hn31, hem, hqm2, hqm4, hen, hqn2, FieldInterpretation.toInt?_cast]
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km := (lt_or_ge km 0).imp hpa id
    try rw [show (env "a" + (env "b" * t)) ^ (km + 1) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try rw [show (env "a" + (env "b" * t)) ^ (km + 2) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 2 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km) 2 hz0
      rwa [show km + ((2 : ℕ) : ℤ) = km + 2 by push_cast; ring] at this]
    try generalize (env "a" + (env "b" * t)) ^ (km) = P0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn := (lt_or_ge kn 0).imp hpb id
    try rw [show (env "c" + (env "d" * t)) ^ (kn + 1) = (env "c" + (env "d" * t)) ^ (kn) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "c" + (env "d" * t))) (kn) 1 hz1
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this]
    try generalize (env "c" + (env "d" * t)) ^ (kn) = P1
    try casesm* _ ∧ _
    field_simp
    ring1

theorem rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.conditions rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.body rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.result rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 3)) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 3))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 4)))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))))))) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction.integrals.head!.2) (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1))))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.complex.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kn : ℂ)) = some (-1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-1 : ℂ)) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kn : ℂ)) = some (1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (1 : ℂ)) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kn : ℂ)) = some (-2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-2 : ℂ)) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kn : ℂ)) = some (2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (2 : ℂ)) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 1) = some (kn - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 2) = some (kn - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + -2) = some (kn + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + -1) = some (kn + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + 1) = some (kn + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + 2) = some (kn + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + -2) = some (kn + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + -1) = some (kn + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + 1) = some (kn + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + 2) = some (kn + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + -2) = some (kn + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + -1) = some (kn + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + 1) = some (kn + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + 2) = some (kn + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + -2) = some (kn + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + -1) = some (kn + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + 1) = some (kn + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + 2) = some (kn + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.complex.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.complex.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.complex.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.complex.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, Defined, eval, hem, hen, FieldInterpretation.toInt?_cast] at h0
  obtain ⟨hpa, hpb⟩ := h0
  have hcm := hcs (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction])
  have hcb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction])
  have hcn := hcs (.ne (.app2 .add (.var "m") (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction])
  have hcd := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction])
  simp [Condition.Holds, Defined, eval, h2] at hcm hcb hcn hcd
  have hc2 := And.intro (And.intro (And.intro hcb hcd) hcm) hcn
  clear hcm hcb hcn hcd
  try simp only [hem] at hc2
  have hpa1 : km + 1 < 0 → ¬env "a" + env "b" * t = 0 := fun h => hpa (by omega)
  have hpa2 : km + 2 < 0 → ¬env "a" + env "b" * t = 0 := fun h => hpa (by omega)
  have hpb1 : kn + 1 < 0 → ¬env "c" + env "d" * t = 0 := fun h => hpb (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, h2, hc2, hem]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, h2, hc2, hem, hqm2, hen, hqn2]
    exact ⟨(lt_or_ge (km + 1) 0).imp hpa1 id, (lt_or_ge (kn + 1) 0).imp hpb1 id⟩
  · simp [Defined, eval, hm1, h2, hc2, hem, hqm2, hen, hqn2]
    exact ⟨hpa1, hpb1⟩
  · simp [DerivativeLaws.complex, rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, eval, IsDifferentiable, Expr.varList, hem, hqm4, hen, FieldInterpretation.toInt?_cast]
    exact ⟨(lt_or_ge (km + 2) 0).imp hpa2 id, (lt_or_ge kn 0).imp hpb id⟩
  · simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, Defined, eval, hem, hqm4, hen, FieldInterpretation.toInt?_cast]
    exact ⟨hpa2, hpb⟩
  · simp [rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction, eval, derivativeExpr, hm1, h2, hm11, hn3, hn21, hn31, hem, hqm2, hqm4, hen, hqn2, FieldInterpretation.toInt?_cast]
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km := (lt_or_ge km 0).imp hpa id
    try rw [show (env "a" + (env "b" * t)) ^ (km + 1) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try rw [show (env "a" + (env "b" * t)) ^ (km + 2) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 2 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km) 2 hz0
      rwa [show km + ((2 : ℕ) : ℤ) = km + 2 by push_cast; ring] at this]
    try generalize (env "a" + (env "b" * t)) ^ (km) = P0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn := (lt_or_ge kn 0).imp hpb id
    try rw [show (env "c" + (env "d" * t)) ^ (kn + 1) = (env "c" + (env "d" * t)) ^ (kn) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "c" + (env "d" * t))) (kn) 1 hz1
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this]
    try generalize (env "c" + (env "d" * t)) ^ (kn) = P1
    try casesm* _ ∧ _
    field_simp
    ring1

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_complex : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion]) (by simp)
    rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_real : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion]) (by simp)
    rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction_holds_complex_integer_exponents : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h2 := h (.int (.var "m")) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction_holds_real_integer_exponents : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h2 := h (.int (.var "m")) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_complex_integer_exponents : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_real_integer_exponents : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_complex_integer_exponents : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_real_integer_exponents : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h2 := h (.int (.var "m")) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction_holds_complex : rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction]) (by simp)
    rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction_holds_real : rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction]) (by simp)
    rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h2 := h (.int (.var "m")) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction_holds_complex : rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionCopy]) (by simp)
    rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction_holds_real : rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionCopy]) (by simp)
    rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      have h1 := h (.ge (.var "m") (.int 2)) (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      have h1 := h (.ge (.var "m") (.int 2)) (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_complex : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction]) (by simp)
    rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_real : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction]) (by simp)
    rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_real : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by simp)
    rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_complex : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by simp)
    rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction_holds_real : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate]) (by simp)
    rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction_holds_complex : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate]) (by simp)
    rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_real : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_complex : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion.conditions rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion.body rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion.result rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : I.root (a + b * x) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (c + d
      * x) 2 * I.root (e + f * x) 2) * h)
  have hn2 : I.root (c + d * x) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (a + b
      * x) 2 * I.root (e + f * x) 2) * h)
  have hn3 : I.root (a + b * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 = I.root (a + b * x) 2 * I.root (c + d
        * x) 2 by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨H9, ⟨H7, H8⟩, hn3⟩, ⟨⟨H7, H8⟩, H9⟩, H10⟩, ⟨H6, H6⟩, ?_⟩
  have hn4 : I.root (e + f * x) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (a + b
      * x) 2 * I.root (c + d * x) 2) * h)
  have hs1 := L.root_sq _ H9
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion_holds_real : rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion_holds_complex : rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion.HoldsForAllExponents .complex := rubi01_01_01_04Version4_16Rule018LinearOverThreeSqrtsOfLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion.conditions rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion.body rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion.result rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, ⟨H8, H9⟩, H10⟩, ⟨H1, H1⟩, ?_⟩
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow (e + f * x) p = X3 at *
  field_simp
  ring

theorem rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion_holds_real : rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion_holds_complex : rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion.HoldsForAllExponents .complex := rubi01_01_01_04Version4_16Rule019ThreeLinearPowersTimesLinearExpansion_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.1.1.4 #15, with c f - d e ≠ 0. -/
def rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")))) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))))]
  independent := ["a", "b", "m", "c", "d", "n", "g", "h", "e", "f"]
  conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
    .gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]
  priority := 200320
  description := "RUBI 1.1.1.4 #15"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:15" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#15"

theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.conditions rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.body rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.result rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "g" = g, env "h" = h, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : c * f - d * e ≠ 0 := fun h => H7 (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := c * f + -1 * d * e) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c
      * f - d * e) ^ k1) k1 (H7)
      (by ring) (by
      rw [show c * f + -1 * d * e = (c * f - d * e) by ring, ])
  have hz1 : f ^ (k1 + 1) = f ^ k1
      * f := zpow_eq_of_exponent_shift (n := k1) H6 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := f) (e := -n + (k1 : 𝕜) - 1 + n + 2) (r := f ^ k1 * f) (k1 + 1) (H6)
      (by push_cast; ring) (hz1)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (c + d * x) ^ k1) (-1) k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H8, hp3.1, mul_ne_zero (mul_ne_zero (inv_ne_zero ((L.pow_ne H9))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H9)))) (H10)⟩, ⟨H8, hp3.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H9))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H9)))⟩, ⟨⟨hp2.1, hp4.1⟩, hp1.1⟩, H10⟩, ⟨⟨hp1.1, hp2.1, mul_ne_zero ((zpow_ne_zero k1 H6)) (H6)⟩, hp2.1, mul_ne_zero ((zpow_ne_zero k1 H6)) (H6)⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H9)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 1) = X2 at *
  generalize (c * f - d * e) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.conditions rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.body rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.result rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "e" = e, env "f" = f, env "g" = g, env "h" = h₀, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, _⟩, H, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hr2 : e + f * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := e) (b := f) (f := fun y => e + f * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hr3 : g + h₀ * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := g) (b := h₀) (f := fun y => g + h₀ * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H2
  have hn1 : a + b * x ≠ 0 := fun h => H8 (by linear_combination I.root (c + d * x) 2 * h)
  have hn2 : (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (a + b
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hr1)) ((L.root_ne_zero H5 hr2))) ((L.root_ne_zero H6 hr3))) (hn1)
  have hn3 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hr1)) ((L.root_ne_zero H5 hr2))) ((L.root_ne_zero H6 hr3))
  refine ⟨⟨⟨⟨⟨H7, H5⟩, H6⟩, hn2⟩, ⟨⟨H7, H5⟩, H6⟩, hn3⟩, ⟨pow_ne_zero _ (H3), pow_ne_zero _ (H3)⟩,
      ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H5 hr2)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H6 hr3)
  have hn4 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize I.root (e + f * x) 2 = X1 at *
  generalize I.root (g + h₀ * x) 2 = X2 at *
  generalize I.root (c + d * x) 2 = X3 at *
  obtain rfl : e = -(f * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : g = -(h₀ * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : a + b * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion_holds_real : rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion_holds_complex : rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.HoldsForAllExponents .complex := rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.conditions rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.body rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.result rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x) (e := 3 * 2⁻¹) (r := I.root (a + b * x) 2 * (a + b
      * x)) 1 H5
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (e + f
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H7 hn1
  have hn3 : -e - f * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (e + f * x) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (e + f * x) 2 * h + 1 * L.root_sq _ H7)
  have hn5 : I.root (g + h₀
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn6 := L.ne_zero_of_root_ne_zero H8 hn5
  have hn7 : -g - h₀ * x ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hn8 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => hn7 (by
    linear_combination -I.root (g + h₀ * x) 2 * h + 1 * L.root_sq _ H8)
  have hn9 : I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 by ring]
    exact mul_ne_zero (hn4) (hn8)
  refine ⟨⟨⟨⟨hr1, H6⟩, ⟨H7, H8⟩, hn9⟩, hr1, ⟨⟨H6, H7⟩, H8⟩, H9⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  have hn10 : I.root (c + d
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn11 := L.ne_zero_of_root_ne_zero H6 hn10
  have hn12 : -c - d * x ≠ 0 := fun h => hn11 (by linear_combination -h)
  have hn13 : I.root (c + d * x) 2 ≠ 0 := fun h => hn12 (by
    linear_combination -I.root (c + d * x) 2 * h + 1 * L.root_sq _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H6
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : a = -(b * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_real : rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_complex : rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.HoldsForAllExponents .complex := rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule := {rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction with
  id := rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body
        rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H10 (by linear_combination h)
  have hn3 : b ^ 2 * d * (b * c + -1 * a * d) * (m + 1) * (m + n + 3) ≠ 0 := by
    rw [show b ^ 2 * d * (b * c + -1 * a * d) * (m + 1) * (m + n + 3) = (-1) * (m + 1)
        * (m + n + 3) * d * b ^ 2 * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H2)) (H5)) (pow_ne_zero _ H3)) (hn2)
  refine ⟨⟨hp1.1, H12⟩, ⟨⟨⟨hn3, hp1.1⟩, hp2.1⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + n + 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule := {rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction with
  id := rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0)]}

theorem rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction, List.cons_append, List.nil_append, AllConditionsHold,
    ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : m = -n - p + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2) * (a + b * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2)) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H10 (by linear_combination h)
  have hn3 : n + p - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn4 : (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1)
        * (a * d - b * c) * (a * f - b * e) * (n + p - (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨⟨hp1.1, H12⟩, H13⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : -n - p + (k1 : 𝕜) - 2 + 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn6 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn7 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p + (k1 : 𝕜) - 2) = X3 at *
  generalize eD1 : -n - p + (k1 : 𝕜) - 2 + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction.conditions rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction.body rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction.result
        rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H6 hn3)) ((L.root_ne_zero H7 hn6))) ((L.root_ne_zero H8 hn9))
  have hn11 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn12 : b * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show b * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * b * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn11)
  have hn13 : 2 * b * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * b * ((k1 : 𝕜) / 2 + 1) = b * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (H1) (hn11)
  refine ⟨⟨hp1.1, ⟨⟨H6, H7⟩, H8⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, H8⟩, hn12⟩, hn13⟩, ⟨fun _ => hn3,
      fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H6 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H8 hn9)
  have hn14 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn11)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize P.pow (a + b * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (k1 : 𝕜) / 2 + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction.HoldsForAllExponents .real :=
    rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex :=
    rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.conditions rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.body rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.result
        rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "e" = e, env "f" = f, env "g" = g,
      env "h" = h₀, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : e + f * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : g + h₀ * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H9) ((L.root_ne_zero H6 hn3))) ((L.root_ne_zero H7 hn6))
  have hn8 : (k1 : 𝕜) + 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn9 : d * (2 * ((k1 : 𝕜) / 2) + 3) ≠ 0 := by
    rw [show d * (2 * ((k1 : 𝕜) / 2) + 3) = d * ((k1 : 𝕜) + 3) by (field_simp)]
    exact mul_ne_zero (H4) (hn8)
  have hn10 := L.ne_zero_of_root_ne_zero H8 H9
  have hn11 : c + d * x ≠ 0 := fun h => hn10 (by linear_combination h)
  refine ⟨⟨hp2.1, ⟨⟨H8, H6⟩, H7⟩, hn7⟩, ⟨⟨⟨⟨⟨⟨H5, H8⟩, H6⟩, H7⟩, hn9⟩, hn9⟩, ⟨fun _ => hn11,
      fun _ => hn3⟩, fun _ => hn6⟩, ?_⟩
  have hx1 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H6 hn3)
  have hx2 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hx3 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn12 : 2 * ((k1 : 𝕜) / 2) + 3 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize P.pow (a + b * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  generalize I.root (g + h₀ * x) 2 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  obtain rfl : e = -(f * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : g = -(h₀ * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X4 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(f * x) + X2 ^ 2) + f * x = D3 at *
  generalize eD4 : (-(h₀ * x) + X3 ^ 2) + h₀ * x = D4 at *
  generalize eD5 : 2 * ((k1 : 𝕜) / 2) + 3 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction_holds_real : rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.HoldsForAllExponents .real :=
    rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction_holds_complex : rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.HoldsForAllExponents .complex :=
    rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction_holds_of_laws InterpretationLaws.complex .complex .complex

end

end OSR.Rubi
