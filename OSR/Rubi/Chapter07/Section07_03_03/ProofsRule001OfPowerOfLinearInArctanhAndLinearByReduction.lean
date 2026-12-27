module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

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

end OSR.Rubi
