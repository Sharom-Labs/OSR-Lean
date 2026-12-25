module

public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To161
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:118"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "q"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15417
  description := "RUBI 7.3.1 #118"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:118" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#118"

/-- integration.rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:123"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 10001
  description := "RUBI 7.3.1 #123"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:123" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#123"

/-- integration.rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:124"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15227
  description := "RUBI 7.3.1 #124"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:124" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#124"

/-- integration.rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:103"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 10108
  description := "RUBI 7.3.4 #103"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:103" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#103"

/-- integration.rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15426
  description := "RUBI 7.3.4 #104"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:104" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#104"

/-- integration.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:98"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "q"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15413
  description := "RUBI 7.3.4 #98"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:98" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#98"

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

theorem rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion_holds_real_integer_exponents : rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.conditions rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.body rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.result rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.integrals
  intro env hc t hF
  rcases hk_m : intValue? (env "m") with _ | k_m
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m] at h
  rcases hk_q : intValue? (env "q") with _ | k_q
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
  · simp only [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hb
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.result) =
        fun w => eval FieldInterpretation.real env (.var "a") * Φ "I1" w + eval FieldInterpretation.real env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    first | ring1 | ring_nf | (trace_state; sorry)

theorem rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.body rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.result rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.integrals
  intro env hc t hF
  rcases hk_m : intValue? (env "m") with _ | k_m
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m] at h
  rcases hk_q : intValue? (env "q") with _ | k_q
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
  · simp only [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hb
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.result) =
        fun w => eval FieldInterpretation.real env (.var "a") * Φ "I1" w + eval FieldInterpretation.real env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    first | ring1 | ring_nf | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_real_integer_exponents : rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.conditions rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.body rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.result rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, hk_m, i2, im1] at h
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_q, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  have hkm : km < 0 := by
    have h := hc (.gt (.int 0) (.var "m")) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_m] at h; exact_mod_cast h
  have hkq : kq < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_q] at h; exact_mod_cast h
  have heq : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h; linear_combination h
  have em2 : intValue? (env "m" + 2) = some (km + 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.body →
      w ≠ 0 ∧ env "d" + env "e" * w ^ 2 ≠ 0 ∧ (kp < 0 → env "a" + env "b" * Real.artanh (env "c" * w) ≠ 0) ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, i2, im1, hkm, show kq < 0 by omega] at h
    first | tauto | (trace_state; sorry)
  obtain ⟨ht0, hB, -, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hB; rw [heq, h0]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1, show kq + 1 < 0 by omega] at hw ⊢
      first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hd0]
  · simp only [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d")⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1]
    rw [zpow_add_one₀ hB kq, zpow_add₀ ht0 km 2]
    generalize t ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    generalize (env "d" + env "e" * t ^ 2) ^ kq = Q
    field_simp
    ring

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.body rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.result rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, i2, im1] at h
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, hk_q, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  have hkm : km < 0 := by
    have h := hc (.gt (.int 0) (.var "m")) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_m] at h; exact_mod_cast h
  have hkq : kq < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_q] at h; exact_mod_cast h
  have heq : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h; linear_combination h
  have em2 : intValue? (env "m" + 2) = some (km + 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.body →
      w ≠ 0 ∧ env "d" + env "e" * w ^ 2 ≠ 0 ∧ (kp < 0 → env "a" + env "b" * Real.artanh (env "c" * w) ≠ 0) ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, i2, im1, hkm, show kq < 0 by omega] at h
    first | tauto | (trace_state; sorry)
  obtain ⟨ht0, hB, -, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hB; rw [heq, h0]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1, show kq + 1 < 0 by omega] at hw ⊢
      first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hd0]
  · simp only [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d")⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1]
    rw [zpow_add_one₀ hB kq, zpow_add₀ ht0 km 2]
    generalize t ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    generalize (env "d" + env "e" * t ^ 2) ^ kq = Q
    field_simp
    ring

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1)))
      (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨-, he⟩, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ^ 2 ≠ 0) ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_two] at h
    tauto
  have hden : ∀ w, -1 < env "c" * w → env "c" * w < 1 → 1 - env "c" ^ 2 * w ^ 2 ≠ 0 := by
    intro w h1 h2
    have := Toolkit.one_sub_sq_ne_zero_of_mem h1 h2
    rwa [mul_pow] at this
  obtain ⟨hk0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hD := hden w hb.2.1 hb.2.2
    simp [Defined, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    refine ⟨fun h => hb.1 (by omega), fun h0 => hD (by linear_combination h0)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he, hq1,
      hb.2.1, hb.2.2]
    intro h
    exact hb.1 (by omega)
  · simp only [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "d" + env "e" * t ^ 2) ^ (k + 1) * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "d" + env "e" * w ^ 2) ^ (k + 1) * (env "a" + env "b" *
          Real.artanh (env "c" * w)) * (2 * env "e" * (env "q" + 1))⁻¹ +
          -(env "b" * env "c") * (2 * env "e" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body =
        t * (env "d" + env "e" * t ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hz).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem hc1 hc2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine (((hP.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hz0]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hk1, mul_pow]
    have hD := hden t hc1 hc2
    generalize (env "d" + env "e" * t ^ 2) ^ k = P
    generalize Real.artanh (env "c" * t) = T
    field_simp
    ring

theorem rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate.conditions rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate.body
    rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate.result rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate.integrals
  exact rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1)))
      (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨-, he⟩, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ^ 2 ≠ 0) ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] at h
    tauto
  have hden : ∀ w, w ≠ 0 → env "c" ≠ 0 → -1 < w⁻¹ * (env "c")⁻¹ → w⁻¹ * (env "c")⁻¹ < 1 →
      1 - env "c" ^ 2 * w ^ 2 ≠ 0 := by
    intro w hw hcz h1 h2
    have hcw : env "c" * w ≠ 0 := mul_ne_zero hcz hw
    have hy2 : (w⁻¹ * (env "c")⁻¹) ^ 2 < 1 := by nlinarith
    have hm : (env "c" * w) ^ 2 * (w⁻¹ * (env "c")⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, ← mul_inv_rev, mul_inv_cancel₀ hcw, one_pow]
    have hgt : 1 < (env "c" * w) ^ 2 := by nlinarith [sq_nonneg (w⁻¹ * (env "c")⁻¹)]
    rw [mul_pow] at hgt
    linarith
  obtain ⟨hk0, ⟨hcz, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have hinv : (env "c" * t)⁻¹ = t⁻¹ * (env "c")⁻¹ := mul_inv_rev _ _
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [hinv]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [hinv]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hD := hden w hb.2.1.2 hb.2.1.1 hb.2.2.1 hb.2.2.2
    simp [Defined, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    refine ⟨fun h => hb.1 (by omega), fun h0 => hD (by linear_combination h0)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he, hq1,
      hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2]
    intro h
    exact hb.1 (by omega)
  · simp only [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "d" + env "e" * t ^ 2) ^ (k + 1) * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "d" + env "e" * w ^ 2) ^ (k + 1) * (env "a" + env "b" *
          Real.artanh (env "c" * w)⁻¹) * (2 * env "e" * (env "q" + 1))⁻¹ +
          -(env "b" * env "c") * (2 * env "e" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body =
        t * (env "d" + env "e" * t ^ 2) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hz).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
      (((hasDerivAt_id' t).const_mul (env "c")).inv hct)).const_mul (env "b")).const_add (env "a")
    refine (((hP.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.inv_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hz0]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hk1]
    have hD := hden t ht0 hcz hc1 hc2
    have hD2 : 1 - (env "c" * t) ^ 2 ≠ 0 := by rwa [mul_pow]
    have key : (1 - ((env "c" * t)⁻¹) ^ 2)⁻¹ * (-(env "c" * 1) / (env "c" * t) ^ 2) =
        env "c" * (1 - env "c" ^ 2 * t ^ 2)⁻¹ := by
      have h3 : 1 - ((env "c" * t)⁻¹) ^ 2 = -(1 - (env "c" * t) ^ 2) / (env "c" * t) ^ 2 := by
        field_simp
        ring
      rw [h3, ← mul_pow]
      field_simp
    rw [key]
    generalize (env "d" + env "e" * t ^ 2) ^ k = P
    generalize Real.artanh (env "c" * t)⁻¹ = T
    field_simp
    ring

theorem rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionNondegenerate.conditions rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionNondegenerate.body
    rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionNondegenerate.result rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionNondegenerate.integrals
  exact rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
      (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hqneg : env "q" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpneg : env "p" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hp : env "p" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : k < -1 := by rw [hq] at hqneg; exact_mod_cast hqneg
  have hl : l < -1 := by rw [hp] at hpneg; exact_mod_cast hpneg
  have hk0 : k < 0 := by omega
  have hl0 : l < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have eq1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have epp : intValue? (env "p" + 1) = some (l + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧
        env "a" + env "b" * Real.artanh (w⁻¹ * (env "c")⁻¹) ≠ 0 ∧
        (¬ env "c" = 0 ∧ ¬ w = 0) ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0, hl0]
      at h
    tauto
  obtain ⟨hD0, hA0, ⟨-, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  have hA0' : env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ ≠ 0 := by rw [mul_inv_rev]; exact hA0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, em1, hkq, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hB.1, hB.2.1, hB.2.2.1.1,
        hB.2.2.1.2, hB.2.2.2.1, hB.2.2.2.2]
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, ep1, hkq, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hB.1, hB.2.1, hB.2.2.1.1,
        hB.2.2.1.2, hB.2.2.2.1, hB.2.2.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, eq1, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb,
      hcz, hd, hp1, hB.1, hB.2.1, hB.2.2.1.2, hB.2.2.2.1, hB.2.2.2.2]
  · simp only [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (t ^ (j - 1) * (env "d" + env "e" * t ^ 2) ^ k *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, em1, hkq, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (j + 1) * (env "d" + env "e" * t ^ 2) ^ k *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, ep1, hkq, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => w ^ j * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (l + 1) *
            (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹ +
          -env "m" * (env "b" * env "c" * (env "p" + 1))⁻¹ * Φ "I1" w +
          env "c" * (env "m" + 2 * env "q" + 2) * (env "b" * (env "p" + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, eq1, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body =
        t ^ j * (env "d" + env "e" * t ^ 2) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l := by
      simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hX := hasDerivAt_zpow j t (Or.inl ht0)
    have hQ := (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)).comp t
      (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hP := (hasDerivAt_zpow (l + 1) _ (Or.inl hA0')).comp t hA
    refine ((((hX.mul hQ).mul hP).mul_const _).add (hΦ1'.const_mul _) |>.add
      (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, add_sub_cancel_right]
    have x1 : t ^ j = t ^ (j - 1) * t := by
      rw [← zpow_add_one₀ ht0, sub_add_cancel]
    have x2 : t ^ (j + 1) = t ^ (j - 1) * t ^ 2 := by
      rw [show j + 1 = (j - 1) + 2 by ring, zpow_add₀ ht0]; norm_cast
    rw [x2, x1, zpow_add_one₀ hD0, zpow_add_one₀ hA0']
    have hjr : ((j : ℤ) : ℝ) = env "m" := hm.symm
    have hk1r : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    have hl1r : ((l + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hjr, hk1r, hl1r]
    have hD := Section07_03.one_sub_mul_sq_ne_zero_of_inv_lt_one hct h1 h2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    generalize t ^ (j - 1) = P
    generalize (env "d" + env "e" * t ^ 2) ^ k = Q
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ = T
    rw [hdenD, he']
    field_simp
    ring

theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.conditions rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.body
    rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.result rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.integrals
  exact rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.3.1 #127: splitting into two integrals. -/
theorem rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.conditions
      rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.body rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.result
      rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.integrals := by
  intro env _ t hF
  simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbci h1 h2
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  field_simp

theorem rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.HoldsForAllExponents .real :=
  rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.1 #115: splitting into two integrals. -/
theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.conditions
      rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.body rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.result
      rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, hi2, hl1, hi3, ho1, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W3 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.HoldsForAllExponents .real :=
  rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 7.3.1 #123: raising `q` by 1. -/
theorem rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.1 #124: raising `q` by 1. -/
theorem rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.1 #118: splitting into two integrals. -/
theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hi1, hl1, hl2, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p * (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbe0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t (m + 1) = W6 at *
  generalize P.pow t m = W7 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 2 * q + 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz7
  grind

theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy_holds_complex : rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy, rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy_holds_real : rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy, rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy_holds_real_integer_exponents : rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy, rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_complex : rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction, rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_real : rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction, rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction, rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_complex : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.conditions rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.body rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.result rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H10⟩, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting_holds_real : rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting_holds_complex : rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.conditions rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.body rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.result rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨⟨H8, H9⟩, hp2.1⟩, H11⟩, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting_holds_real : rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting_holds_complex : rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

/-- RUBI 7.3.1 #125, with -e d^(-1) ≥ 0. -/
def rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:125"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 207458
  description := "RUBI 7.3.1 #125"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:125" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#125"

theorem rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate.conditions rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate.body rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate.result rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, Hg2⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2]
  have hq_1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp
  have hn2 : x * I.root (-1 * e * d⁻¹) 2 - 1 ≠ 0 := fun h => H8 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) * (x * I.root (-1 * e
        * d⁻¹) 2 + 1) ^ 2) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn3 : (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e
        * d⁻¹) 2 - 1) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : x * I.root (-1 * e * d⁻¹) 2 + 1 ≠ 0 := fun h => H8 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) ^ 2 * (x * I.root (-1 * e
        * d⁻¹) 2 + 1)) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn5 : (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e * d⁻¹) 2 + 1) ^ 2 by ring]
    exact pow_ne_zero _ hn4
  have hn6 : 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 ≠ 0 := by
    rw [show 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 = 4 * I.root (-1 * e * d⁻¹) 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3)))))) (pow_ne_zero _ H3)
  refine ⟨⟨⟨⟨H6, hp1.1⟩, ⟨H3, (L.rootDefined_of_nonneg _ Hg2)⟩, hn3⟩, ⟨H6, hp1.1⟩, ⟨H3,
      (L.rootDefined_of_nonneg _ Hg2)⟩, hn5⟩, ⟨⟨⟨H3, (L.rootDefined_of_nonneg _ Hg2)⟩, hn6⟩, ⟨H3,
      (L.rootDefined_of_nonneg _ Hg2)⟩, hn6⟩, ?_⟩
  have hx1 : (a + I.fn .arctanh (variableC * x) * b) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : I.root (-1 * e
      * d⁻¹) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3))))
  have hn7 : 1 + -1 * I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn8 : 1 + I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn10 : d + e * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hs1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.root (-1 * e * d⁻¹) 2 = X3 at *
  obtain rfl : e = -(d * X3 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X3 * x = D1 at *
  generalize eD2 : 1 + X3 * x = D2 at *
  generalize eD3 : d + (-(d * X3 ^ 2)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate_holds_real : rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate.HoldsForAllExponents .real := rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate_holds_complex : rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate.HoldsForAllExponents .complex := rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 7.3.1 #126, with -e d^(-1) ≥ 0. -/
def rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:126"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 207459
  description := "RUBI 7.3.1 #126"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:126" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#126"

theorem rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate.conditions rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate.body rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate.result rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, Hg2⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : a + I.fn .arctanh (variableC * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, ])
  simp only [hp1.2]
  have hq_1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp
  have hn2 : x * I.root (-1 * e * d⁻¹) 2 - 1 ≠ 0 := fun h => H9 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) * (x * I.root (-1 * e
        * d⁻¹) 2 + 1) ^ 2) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn3 : (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e
        * d⁻¹) 2 - 1) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : x * I.root (-1 * e * d⁻¹) 2 + 1 ≠ 0 := fun h => H9 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) ^ 2 * (x * I.root (-1 * e
        * d⁻¹) 2 + 1)) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn5 : (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e * d⁻¹) 2 + 1) ^ 2 by ring]
    exact pow_ne_zero _ hn4
  have hn6 : 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 ≠ 0 := by
    rw [show 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 = 4 * I.root (-1 * e * d⁻¹) 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3)))))) (pow_ne_zero _ H3)
  refine ⟨⟨⟨⟨⟨H6, H7⟩, hp1.1⟩, ⟨H3, (L.rootDefined_of_nonneg _ Hg2)⟩, hn3⟩, ⟨⟨H6, H7⟩, hp1.1⟩, ⟨H3,
      (L.rootDefined_of_nonneg _ Hg2)⟩, hn5⟩, ⟨⟨⟨H3, (L.rootDefined_of_nonneg _ Hg2)⟩, hn6⟩, ⟨H3,
      (L.rootDefined_of_nonneg _ Hg2)⟩, hn6⟩, ?_⟩
  have hx1 : (a + I.fn .arctanh (variableC * x)⁻¹ * b) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : I.root (-1 * e
      * d⁻¹) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3))))
  have hn7 : 1 + -1 * I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn8 : 1 + I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  have hn10 : d + e * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hs1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.root (-1 * e * d⁻¹) 2 = X3 at *
  obtain rfl : e = -(d * X3 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X3 * x = D1 at *
  generalize eD2 : 1 + X3 * x = D2 at *
  generalize eD3 : d + (-(d * X3 ^ 2)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate_holds_real : rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate.HoldsForAllExponents .real := rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate_holds_complex : rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate.HoldsForAllExponents .complex := rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.conditions rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.body rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.result rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.integrals :=
        by
  refine L.reduction_holds (derivative% rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * variableC * (p + 1) ≠ 0 := by
    rw [show b * variableC * (p + 1) = b * variableC * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn6 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn7 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_real : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .real := rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_complex : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .complex :=
    rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.conditions
        rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.body rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.result
        rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * variableC * (p + 1) ≠ 0 := by
    rw [show b * variableC * (p + 1) = b * variableC * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn6 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn7 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents
    .real := rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents
    .complex := rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.conditions rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.body
        rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.result rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * variableC * (p + 1) ≠ 0 := by
    rw [show b * variableC * (p + 1) = b * variableC * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn6 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn7 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_real : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.HoldsForAllExponents .real :=
    rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_complex : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.HoldsForAllExponents .complex :=
    rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (lc : LogDerivativeLaws I)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.conditions rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.body rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.result rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.integrals :=
        by
  refine L.reduction_holds (derivative% rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "f" = f, env "g" = g,
      env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hz1 : (a + I.fn .arctanh (variableC * x) * b) ^ (k1 + 1) = (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, hz1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arctanh (variableC * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : b * variableC * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * variableC * d * ((k1 : 𝕜) + 1) = b * variableC * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H5)) (hn2)
  refine ⟨⟨⟨H7, hp2.1⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨⟨H7, hp2.1⟩, H9⟩, hn3⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl, fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : f + g * x ≠ 0 := (lc.ln_ne _ H9)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.ln (f + g * x) = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  generalize eD4 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.conditions
        rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.body rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.result
        rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "f" = f, env "g" = g,
      env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hz1 : (a + I.fn .arctanh (variableC * x) * b) ^ (k1 + 1) = (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, hz1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arctanh (variableC * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : b * variableC * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * variableC * d * ((k1 : 𝕜) + 1) = b * variableC * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H5)) (hn2)
  refine ⟨⟨⟨H7, hp2.1⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨⟨H7, hp2.1⟩, H9⟩, hn3⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl, fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : f + g * x ≠ 0 := (lc.ln_ne _ H9)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.ln (f + g * x) = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  generalize eD4 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads], fun E _ =>
    rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01 .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E)
        (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.conditions rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.body
        rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.result rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "f" = f, env "g" = g,
      env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hz1 : (a + I.fn .arctanh (variableC * x) * b) ^ (k1 + 1) = (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, hz1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arctanh (variableC * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : b * variableC * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * variableC * d * ((k1 : 𝕜) + 1) = b * variableC * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H5)) (hn2)
  refine ⟨⟨⟨H7, hp2.1⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨⟨H7, hp2.1⟩, H9⟩, hn3⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl, fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : f + g * x ≠ 0 := (lc.ln_ne _ H9)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.ln (f + g * x) = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  generalize eD4 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads], fun E _ =>
    rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

end

end OSR.Rubi

