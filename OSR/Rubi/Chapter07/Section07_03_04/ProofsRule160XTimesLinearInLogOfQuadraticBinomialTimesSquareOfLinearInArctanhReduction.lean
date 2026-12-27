module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolic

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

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

/-- integration.rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:164"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "g")) (.int 0)]
  priority := 10003
  description := "RUBI 7.3.1 #164"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:164" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#164"

/-- integration.rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:144"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "g")) (.int 0)]
  priority := 10111
  description := "RUBI 7.3.4 #144"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:144" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#144"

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

theorem rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "f" + env "g" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g"))
      (.int 0)) (by simp [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hg : env "g" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "g")) (.int 0)) (by simp [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg' : env "g" = -(env "c" ^ 2 * env "f") := by linear_combination hrel
  have hcz : env "c" ≠ 0 := by
    intro h; apply hg; rw [hg', h]; ring
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body →
      0 < env "f" + env "g" * w ^ 2 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hL0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, hB.1, hB.2.1, hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      have hq := Section07_03.one_sub_mul_sq_ne_zero hB.2.1 hB.2.2
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hB.2.1, hB.2.2, sub_eq_add_neg] at hq ⊢
      exact hq
  · filter_upwards [hF] with w hw
    have hB := hD w hw
    simp [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hg, hcz, hB.1,
      hB.2.1, hB.2.2]
  · simp only [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) *
        (env "a" + env "b" * Real.artanh (env "c" * t))) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ 2 * (env "a" + env "b" * Real.artanh (env "c" * t)) *
        (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real
        (assignmentWithIntegralValues env (rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "f" + env "g" * w ^ 2) *
              (env "d" + env "e" * Real.log (env "f" + env "g" * w ^ 2)) *
              (env "a" + env "b" * Real.artanh (env "c" * w)) ^ 2 * (2 * env "g")⁻¹ +
            -(env "e" * 2⁻¹) * (w ^ 2 * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ 2) +
            env "b" * (env "c")⁻¹ * Φ "I1" w + env "b" * env "c" * env "e" * Φ "I2" w := by
      funext w
      simp [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body =
        t * (env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ 2 := by
      simp [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hQ := hasDerivAt_real_const_add_const_mul_sq (env "f") (env "g") t
    have hLn := (hQ.log hL0.ne').const_mul (env "e") |>.const_add (env "d")
    have hA2 := hA.pow 2
    have hX2 := hasDerivAt_pow 2 t
    refine (((((hQ.mul hLn).mul hA2).mul_const _).add
      ((hX2.mul hA2).const_mul _)).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    have hD' := Section07_03.one_sub_mul_sq_ne_zero h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    have hL' : env "f" + env "g" * t ^ 2 ≠ 0 := hL0.ne'
    have hf : env "f" ≠ 0 := by
      intro h; apply hg; rw [hg', h]; ring
    have hfac : env "f" + env "g" * t ^ 2 = env "f" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [hg']; ring
    generalize Real.log (env "f" + env "g" * t ^ 2) = L
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = A
    rw [hfac] at hL' ⊢
    rw [hg']
    field_simp
    ring

theorem rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionNondegenerate.conditions rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionNondegenerate.body
    rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionNondegenerate.result rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionNondegenerate.integrals
  exact rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

