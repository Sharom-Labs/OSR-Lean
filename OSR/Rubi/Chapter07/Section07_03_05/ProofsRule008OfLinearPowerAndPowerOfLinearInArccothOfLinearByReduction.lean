module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15211
  description := "RUBI 7.3.2 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#8"

/-- integration.rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15219
  description := "RUBI 7.3.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#8"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `artanh(1/(c + d x))` has derivative `d / (1 - (c + d x)^2)`. -/
theorem Section07_03_05.hasDerivAt_artanh_inv_linear {c d t : ℝ} (h0 : c + d * t ≠ 0)
    (h1 : -1 < (c + d * t)⁻¹) (h2 : (c + d * t)⁻¹ < 1) :
    HasDerivAt (fun w => Real.artanh (c + d * w)⁻¹) (d * (1 - (c + d * t) ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
    ((Toolkit.hasDerivAt_real_linear c d t).inv h0)
  refine h.congr_deriv ?_
  have hY : 1 - (c + d * t) ^ 2 ≠ 0 := by
    have hlt : ((c + d * t)⁻¹) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
    have hp : 0 < (c + d * t) ^ 2 := by positivity
    rw [inv_pow, inv_lt_one₀ hp] at hlt
    linarith
  have hY3 : (c + d * t) ^ 2 - 1 ≠ 0 := by intro h; apply hY; linarith
  rw [inv_pow, show (1 - ((c + d * t) ^ 2)⁻¹) = ((c + d * t) ^ 2 - 1) / (c + d * t) ^ 2 by
    field_simp]
  rw [show (1 - (c + d * t) ^ 2) = -((c + d * t) ^ 2 - 1) by ring]
  field_simp

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.conditions rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.body
    rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.integrals
  intro env hc t hF
  have hW : env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hmneg : env "m" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hf, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hj : j < -1 := by
    have : (j : ℝ) < -1 := hm ▸ hmneg
    exact_mod_cast this
  have hj0 : j < 0 := by omega
  have hj1 : j + 1 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.body →
      env "e" + env "f" * w ≠ 0 ∧ env "c" + env "d" * w ≠ 0 ∧
        (-1 < (env "c" + env "d" * w)⁻¹ ∧ (env "c" + env "d" * w)⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, hj0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hL0, h0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hLw, hw0, hw1, hw2⟩ := hD w hw
    have hq := Toolkit.one_sub_sq_ne_zero_of_inv_mem hw1 hw2
    simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw0, hw1, hw2, hLw,
      sub_eq_add_neg] at hq ⊢
    exact hq
  · filter_upwards [hF] with w hw
    obtain ⟨hLw, hw0, hw1, hw2⟩ := hD w hw
    simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, hf, hm1, hk0,
      hw0, hw1, hw2, hLw]
  · simp only [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ (k - 1) *
        (1 - (env "c" + env "d" * t) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.result) =
        fun w => (env "e" + env "f" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * w)⁻¹) ^ k *
            (env "f" * (env "m" + 1))⁻¹ +
          -env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.body =
        (env "e" + env "f" * t) ^ j *
          (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k := by
      simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hA := ((Section07_03_05.hasDerivAt_artanh_inv_linear h0 h1 h2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (j + 1) _ (Or.inl hL0)).comp t
      (Toolkit.hasDerivAt_real_linear (env "e") (env "f") t)
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hY := Toolkit.one_sub_sq_ne_zero_of_inv_mem h1 h2
    generalize (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k = R1
    generalize (env "e" + env "f" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ (j + 1) = P1
    generalize env "c" + env "d" * t = y at hY ⊢
    field_simp
    ring

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate.conditions rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate.body
    rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate.result rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate.integrals
  exact rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

end

end OSR.Rubi
