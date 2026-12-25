module

public import OSR.Core.Calculus
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.11: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

abbrev Section06_03_11.hyperbolicTangentExpression := Expr.app1 .tanh

abbrev Section06_03_11.hyperbolicCotangentExpression := Expr.app1 .coth

/-- Rubi 6.3.11, release cell 1. -/
def rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m:1"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section06_03_11.hyperbolicTangentExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (Toolkit.powerExpression (.var "x") (.var "n"))))))) (.var "p"))
  result := (Toolkit.productExpression (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.sumExpression (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "n") (.int (-1)))) (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section06_03_11.hyperbolicTangentExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1",(Toolkit.powerExpression (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "n") (.int (-1)))), .gt (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "n") (.int (-1)))) (.int (0)), .int (.var "p")]
  priority := 6014
  description := "Rubi 6.3.11 cell 1 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#1", license := some "MIT"}]}

/-- Rubi 6.3.11, release cell 2. -/
def rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m:2"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section06_03_11.hyperbolicCotangentExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (Toolkit.powerExpression (.var "x") (.var "n"))))))) (.var "p"))
  result := (Toolkit.productExpression (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.sumExpression (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "n") (.int (-1)))) (Toolkit.productExpression (.int (-1)) (.int (1))))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section06_03_11.hyperbolicCotangentExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1",(Toolkit.powerExpression (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "n") (.int (-1)))), .gt (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "n") (.int (-1)))) (.int (0)), .int (.var "p")]
  priority := 6015
  description := "Rubi 6.3.11 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#2", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.3.11 #11 -/
def rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction : CalculusRule where
  id := "integration.rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.var "x") (.var "m"))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9812
  description := "RUBI 6.3.11 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:11" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#11"

/-- RUBI 6.3.11 #12 -/
def rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction : CalculusRule where
  id := "integration.rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.var "x") (.var "m"))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9813
  description := "RUBI 6.3.11 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:12" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#12"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 6.3.11 #9 -/
def rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0),
    .int (.var "p"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206728
  description := "RUBI 6.3.11 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:9" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#9"

/-- RUBI 6.3.11 #10 -/
def rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0),
    .int (.var "p"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206729
  description := "RUBI 6.3.11 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:10" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#10"

/-- RUBI 6.3.11 #19 -/
def rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction : CalculusRule where
  id := "integration.rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["m", "a", "b", "n", "p", "q"]
  conditions := [.rat (.var "m"),
    .int (.var "n"),
    .ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .eq (.var "q") (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206738
  description := "RUBI 6.3.11 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:19" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#19"

/-- RUBI 6.3.11 #20 -/
def rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction : CalculusRule where
  id := "integration.rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["m", "a", "b", "n", "p", "q"]
  conditions := [.rat (.var "m"),
    .int (.var "n"),
    .ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .eq (.var "q") (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206739
  description := "RUBI 6.3.11 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:20" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#20"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 6.3.11 #5 -/
def rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["a", "b", "c", "d", "u0", "u1", "n", "p"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206724
  description := "RUBI 6.3.11 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:5" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#5"

/-- RUBI 6.3.11 #6 -/
def rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["a", "b", "c", "d", "u0", "u1", "n", "p"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206725
  description := "RUBI 6.3.11 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:6" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#6"

end

end OSR.Rubi
