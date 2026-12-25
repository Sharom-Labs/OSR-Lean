module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 10004
  description := "RUBI 7.3.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#17"

/-- integration.rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15200
  description := "RUBI 7.3.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:18" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#18"

/-- integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 10027
  description := "RUBI 7.3.1 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#9"

/-- integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 10033
  description := "RUBI 7.3.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p.m#1"

/-- integration.rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15410
  description := "RUBI 7.3.3 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:10" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p.m#10"

/-- integration.rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 10102
  description := "RUBI 7.3.3 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p.m#9"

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))
      (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨he, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ≠ 0) ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
    tauto
  have hden : ∀ w, -1 < env "c" * w → env "c" * w < 1 → 1 - env "c" ^ 2 * w ^ 2 ≠ 0 := by
    intro w h1 h2
    have := Toolkit.one_sub_sq_ne_zero_of_mem h1 h2
    rwa [mul_pow] at this
  obtain ⟨hk0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hD := hden w hb.2.1 hb.2.2
    simp [Defined, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    refine ⟨fun h => hb.1 (by omega), fun h0 => hD (by linear_combination h0)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, he, hq1, hb.2.1, hb.2.2]
    intro h
    exact hb.1 (by omega)
  · simp only [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "d" + env "e" * t) ^ (k + 1) * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "b" *
          Real.artanh (env "c" * w)) * (env "e" * (env "q" + 1))⁻¹ +
          -(env "b" * env "c") * (env "e" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body =
        (env "d" + env "e" * t) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkq]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hz).comp t (Toolkit.hasDerivAt_real_linear (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem hc1 hc2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine (((hP.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hz0]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hk1, mul_pow]
    have hD := hden t hc1 hc2
    generalize (env "d" + env "e" * t) ^ k = P
    generalize Real.artanh (env "c" * t) = T
    field_simp
    ring

theorem rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.conditions rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.body
    rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.result rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.integrals
  exact rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))
      (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨he, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ≠ 0) ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_neg_one] at h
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
  · simp only [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hD := hden w hb.2.1.2 hb.2.1.1 hb.2.2.1 hb.2.2.2
    simp [Defined, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    refine ⟨fun h => hb.1 (by omega), fun h0 => hD (by linear_combination h0)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, he, hq1,
      hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2]
    intro h
    exact hb.1 (by omega)
  · simp only [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "d" + env "e" * t) ^ (k + 1) * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "b" *
          Real.artanh (env "c" * w)⁻¹) * (env "e" * (env "q" + 1))⁻¹ +
          -(env "b" * env "c") * (env "e" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body =
        (env "d" + env "e" * t) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hz).comp t (Toolkit.hasDerivAt_real_linear (env "d") (env "e") t)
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
    generalize (env "d" + env "e" * t) ^ k = P
    generalize Real.artanh (env "c" * t)⁻¹ = T
    field_simp
    ring

theorem rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate_holds_real_integer_exponents : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.conditions rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.body
    rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.result rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.integrals
  exact rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hrel : env "c" ^ 2 * env "d" ^ 2 = env "e" ^ 2 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))
      (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hd : env "d" ≠ 0 := by
    intro h; apply he
    have : env "e" ^ 2 = 0 := by rw [← hrel, h]; ring
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  -- `1 + e x / d > 0` where `|c x| < 1`, since `(e/d)^2 = c^2`
  have hlin : ∀ w : ℝ, -1 < env "c" * w → env "c" * w < 1 →
      0 < 1 + env "e" * w * (env "d")⁻¹ := by
    intro w h1 h2
    have hsq : (env "e" * w * (env "d")⁻¹) ^ 2 = (env "c" * w) ^ 2 := by
      field_simp
      linear_combination w ^ 2 * hrel.symm
    have hab : |env "e" * w * (env "d")⁻¹| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one, hsq, sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
    have := (abs_lt.mp hab).1
    linarith
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hL0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨-, hw1, hw2⟩ := hD w hw
    have hq := Section07_03.one_sub_mul_sq_ne_zero hw1 hw2
    have hl := hlin w hw1 hw2
    simp [Defined, eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw1, hw2, hl, hl.ne', hd,
      sub_eq_add_neg] at hq ⊢
    exact hq
  · filter_upwards [hF] with w hw
    obtain ⟨-, hw1, hw2⟩ := hD w hw
    have hl := hlin w hw1 hw2
    simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, he, hd, hk0, hw1, hw2,
      hl, hl.ne']
  · simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
          Real.log (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => -(env "a" + env "b" * Real.artanh (env "c" * w)) ^ k *
            Real.log (2 * (1 + env "e" * w * (env "d")⁻¹)⁻¹) * (env "e")⁻¹ +
          env "b" * env "c" * env "p" * (env "e")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate.body =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (env "d" + env "e" * t)⁻¹ := by
      simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hl := hlin t h1 h2
    have hA := ((Section07_03.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    have hU : HasDerivAt (fun w => 1 + env "e" * w * (env "d")⁻¹) (env "e" * (env "d")⁻¹) t := by
      have := (((hasDerivAt_id' t).const_mul (env "e")).mul_const (env "d")⁻¹).const_add 1
      simpa using this
    have hLg := ((hU.inv hl.ne').const_mul 2).log
      (by positivity : (2 : ℝ) * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ≠ 0)
    refine (((hQ.neg.mul hLg).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.inv_apply, Function.comp_apply]
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hkr]
    have hD' := Section07_03.one_sub_mul_sq_ne_zero h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    have hl' : env "d" + env "e" * t ≠ 0 := hL0
    have hl'' : 1 + env "e" * t * (env "d")⁻¹ ≠ 0 := hl.ne'
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R1
    generalize Real.log (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) = L
    field_simp
    ring

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate_holds_real_integer_exponents : rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate.conditions rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate.body
    rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate.result rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate.integrals
  exact rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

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

/-- 7.3.1 #17: raising `q` by 1. -/
theorem rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.1 #18: raising `q` by 1. -/
theorem rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.3 #9: raising `q` by 1. -/
theorem rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.conditions
      rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.body rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.result
      rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate_holds_real : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate_holds_complex : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.3 #10: raising `q` by 1. -/
theorem rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.conditions
      rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.body rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.result
      rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate_holds_real : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate_holds_complex : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.3.3 #17: rewriting as another integral. -/
theorem rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.conditions
      rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.body rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.result
      rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hfa1 : 1 + (-(c * W3) ^ 2) = 1 + (-(c ^ 2 * W3 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W3 ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_real : rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.HoldsForAllExponents .real :=
  rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_complex : rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.HoldsForAllExponents .complex :=
  rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.3.3 #18: rewriting as another integral. -/
theorem rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.conditions
      rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.body rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.result
      rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdi h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hfa1 : 1 + (-(c * W3)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W3 ^ 2))) * (-((c * W3) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W3 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W3 ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz7 : a + b * z1 = z7 at *
  field_simp

theorem rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_real : rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.HoldsForAllExponents .real :=
  rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_complex : rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.HoldsForAllExponents .complex :=
  rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.3.3 #19: rewriting as the same integral. -/
theorem rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.conditions
      rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.body rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.result
      rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_real : rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_complex : rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 7.3.3 #20: rewriting as the same integral. -/
theorem rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.conditions
      rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.body rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.result
      rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_real : rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_complex : rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.conditions rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.body rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.result rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hz1 : (d + e * x) ^ (k2 + 1) = (d + e * x) ^ k2 * (d + e
      * x) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜) + 1) (r := (d + e * x) ^ k2 * (d + e
      * x)) (k2 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x) ^ k2) k2 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hz2 : (a + I.fn .arctanh (variableC * x) * b) ^ (k1 - 1) = (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x)
      * b)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + -1) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x) * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, hz2])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC * x)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1 * (a + I.fn .arctanh (variableC * x)
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn3 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn4 : 1 + -1 * variableC ^ 2 * x ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * x ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : e * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show e * ((k2 : 𝕜) + 1) = e * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H3) (hn5)
  refine ⟨⟨⟨H8, hp6.1⟩, hp3.1, hn4⟩, ⟨⟨⟨⟨hp3.1, H8, hp2.1⟩, hn6⟩, hn6⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H8 rfl⟩, ?_⟩
  have hn7 : a + I.fn .arctanh (variableC * x) * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn8 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn9 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  rw [show 1 + -1 * variableC ^ 2 * x ^ 2 = 1 + -(variableC * x) ^ 2 by ring]
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize (d + e * x) ^ k2 = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD2 : 1 + -(variableC * x) ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction_holds_real : rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .real := rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction_holds_complex : rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .complex := rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.conditions rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.body rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.result rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, ])
  have hz1 : (d + e * x) ^ (k2 + 1) = (d + e * x) ^ k2 * (d + e
      * x) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜) + 1) (r := (d + e * x) ^ k2 * (d + e
      * x)) (k2 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x) ^ k2) k2 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hz2 : (a + I.fn .arctanh (variableC * x)⁻¹ * b) ^ (k1 - 1) = (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k1 * (a + I.fn .arctanh (variableC * x)⁻¹
      * b)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k1 : 𝕜) + -1) (r := (a + I.fn .arctanh (variableC * x)⁻¹ * b) ^ k1
      * (a + I.fn .arctanh (variableC * x)⁻¹ * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, hz2])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + I.fn .arctanh (variableC * x)⁻¹ * b) ^ k1 * (a + I.fn .arctanh (variableC * x)⁻¹
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : x ≠ 0 := fun h => H8 (by linear_combination variableC * h)
  have hn2 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn4 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn5 : 1 + -1 * variableC ^ 2 * x ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * x ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn4)
  have hn6 : (k2 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : e * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show e * ((k2 : 𝕜) + 1) = e * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H3) (hn6)
  refine ⟨⟨⟨⟨H8, H9⟩, hp6.1⟩, hp3.1, hn5⟩, ⟨⟨⟨⟨hp3.1, ⟨H8, H9⟩, hp2.1⟩, hn7⟩, hn7⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hn8 : a + I.fn .arctanh (variableC * x)⁻¹ * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn9 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn2) (hn4)) (mul_ne_zero (pow_ne_zero _ H6) (pow_ne_zero _ hn3))
  have hn10 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize (d + e * x) ^ k2 = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD2 : 1 + -(variableC * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) + 1 = D3 at *
  generalize eD4 : 1 + -1 * variableC ^ 2 * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction_holds_real : rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .real := rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction_holds_complex : rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .complex := rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.conditions rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.body rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.result rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := variableM + 1) (r := P.pow (d + e * x) variableM * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := variableM + 1 + -1) (r := P.pow (d + e * x) variableM) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : P.pow x n * variableC - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * variableC) - 1) * h)
  have hn2 : P.pow x n * variableC + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * variableC) + 1) * h)
  have hn3 : 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : variableM + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (variableM + 1) ≠ 0 := by
    rw [show e * (variableM + 1) = e * (variableM + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, H8, H9⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(variableC * P.pow x n) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * P.pow x n) ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn7 : variableM + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = 1 + -(variableC * P.pow x n) ^ 2 by ring]
  generalize P.pow (d + e * x) variableM = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (variableC * X2) = X3 at *
  generalize eD1 : 1 + -(variableC * X2) ^ 2 = D1 at *
  generalize eD2 : variableM + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction_holds_real : rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.HoldsForAllExponents .real := rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction_holds_complex : rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.HoldsForAllExponents .complex := rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.conditions rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.body
        rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.result rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := variableM + 1) (r := P.pow (d + e * x) variableM * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := variableM + 1 + -1) (r := P.pow (d + e * x) variableM) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : P.pow x n * variableC - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * variableC) - 1) * h)
  have hn2 : P.pow x n * variableC + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * variableC) + 1) * h)
  have hn3 : 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : variableM + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (variableM + 1) ≠ 0 := by
    rw [show e * (variableM + 1) = e * (variableM + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, H8, H9⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(variableC * P.pow x n) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * P.pow x n) ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn7 : variableM + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = 1 + -(variableC * P.pow x n) ^ 2 by ring]
  generalize P.pow (d + e * x) variableM = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (variableC * X2) = X3 at *
  generalize eD1 : 1 + -(variableC * X2) ^ 2 = D1 at *
  generalize eD2 : variableM + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_real : rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.HoldsForAllExponents .real :=
    rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_complex : rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.HoldsForAllExponents .complex :=
    rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.conditions rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.body rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.result rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := variableM + 1) (r := P.pow (d + e * x) variableM * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := variableM + 1 + -1) (r := P.pow (d + e * x) variableM) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hn1 : P.pow x n * variableC - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (variableC * P.pow x n)⁻¹ ^ 2 = (P.pow x n * variableC - 1) * ((P.pow x n
        * variableC + 1) / (P.pow x n ^ 2 * variableC ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn2 : P.pow x n * variableC + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (variableC * P.pow x n)⁻¹ ^ 2 = (P.pow x n * variableC + 1) * ((P.pow x n
        * variableC - 1) / (P.pow x n ^ 2 * variableC ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn3 : 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : variableM + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (variableM + 1) ≠ 0 := by
    rw [show e * (variableM + 1) = e * (variableM + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, ⟨H8, H9⟩, H10⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H10 rfl⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(variableC * P.pow x n)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * P.pow x n)⁻¹ ^ 2 = ((P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1)) / (P.pow x n ^ 2 * variableC ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn2)) (mul_ne_zero (pow_ne_zero _ (L.pow_ne H8))
        (pow_ne_zero _ H5))
  have hn7 : variableM + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize P.pow (d + e * x) variableM = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (variableC * X2)⁻¹ = X3 at *
  generalize eD1 : 1 + -(variableC * X2)⁻¹ ^ 2 = D1 at *
  generalize eD2 : variableM + 1 = D2 at *
  generalize eD3 : 1 + -1 * variableC ^ 2 * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction_holds_real : rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.HoldsForAllExponents .real := rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction_holds_complex : rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.HoldsForAllExponents .complex := rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.conditions rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.body
        rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.result rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := variableM + 1) (r := P.pow (d + e * x) variableM * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := variableM + 1 + -1) (r := P.pow (d + e * x) variableM) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hn1 : P.pow x n * variableC - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (variableC * P.pow x n)⁻¹ ^ 2 = (P.pow x n * variableC - 1) * ((P.pow x n
        * variableC + 1) / (P.pow x n ^ 2 * variableC ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn2 : P.pow x n * variableC + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (variableC * P.pow x n)⁻¹ ^ 2 = (P.pow x n * variableC + 1) * ((P.pow x n
        * variableC - 1) / (P.pow x n ^ 2 * variableC ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn3 : 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : variableM + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (variableM + 1) ≠ 0 := by
    rw [show e * (variableM + 1) = e * (variableM + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, ⟨H8, H9⟩, H10⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H10 rfl⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(variableC * P.pow x n)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * P.pow x n)⁻¹ ^ 2 = ((P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1)) / (P.pow x n ^ 2 * variableC ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn2)) (mul_ne_zero (pow_ne_zero _ (L.pow_ne H8))
        (pow_ne_zero _ H5))
  have hn7 : variableM + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize P.pow (d + e * x) variableM = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (variableC * X2)⁻¹ = X3 at *
  generalize eD1 : 1 + -(variableC * X2)⁻¹ ^ 2 = D1 at *
  generalize eD2 : variableM + 1 = D2 at *
  generalize eD3 : 1 + -1 * variableC ^ 2 * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_real : rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.HoldsForAllExponents .real :=
    rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_complex : rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.HoldsForAllExponents .complex :=
    rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01_holds_complex : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01, rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01_holds_real : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01, rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01, rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction_holds_complex : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction, rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction_holds_real : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction, rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction, rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule010LinearPowerTimesLinearInArccothReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_03Rule010LinearPowerTimesLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy_holds_complex : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy, rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy_holds_real : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy, rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy_holds_real_integer_exponents : rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy, rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_03Rule009LinearPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents
