module

public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int 2) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12024
  description := "RUBI 6.7.9 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:4" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section06_07_09.real_cosh_eq_exp_add_inv (x : ℝ) : Real.cosh x = (Real.exp x + (Real.exp x)⁻¹) / 2 := by
  rw [Real.cosh_eq, Real.exp_neg]

theorem Section06_07_09.real_sinh_eq_exp_sub_inv (x : ℝ) : Real.sinh x = (Real.exp x - (Real.exp x)⁻¹) / 2 := by
  rw [Real.sinh_eq, Real.exp_neg]

theorem Section06_07_09.complex_cosh_eq_exp_add_inv (x : ℂ) : Complex.cosh x = (Complex.exp x + (Complex.exp x)⁻¹) / 2 := by
  rw [← Complex.exp_neg]; linear_combination (1 / 2 : ℂ) * Complex.two_cosh x

theorem Section06_07_09.complex_sinh_eq_exp_sub_inv (x : ℂ) : Complex.sinh x = (Complex.exp x - (Complex.exp x)⁻¹) / 2 := by
  rw [← Complex.exp_neg]; linear_combination (1 / 2 : ℂ) * Complex.two_sinh x

theorem rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.conditions rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.result rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.integrals
  intro env hc t hF
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1))
      (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  have hpm : env "a" = env "b" ∨ env "a" = -env "b" := by
    have : (env "a" - env "b") * (env "a" + env "b") = 0 := by linear_combination hab
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m")
    (.int 1))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
  have hb : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hm1 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hm1' : ¬ m + 1 < 0 := by omega
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body →
      env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hm0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  have hDE : ∀ w, env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 →
      env "a" + env "b" * Real.exp (env "c" + env "d" * w) ≠ 0 := by
    intro w hw h
    apply hw
    rcases hpm with ha | ha <;> rw [ha] at h ⊢
    · have h1 : Real.exp (env "c" + env "d" * w) = -1 :=
        mul_left_cancel₀ hb (show env "b" * Real.exp (env "c" + env "d" * w) = env "b" *
            (-1) by linear_combination h)
      rw [Section06_07_09.real_cosh_eq_exp_add_inv, h1]
      norm_num
    · have h1 : Real.exp (env "c" + env "d" * w) = 1 :=
        mul_left_cancel₀ hb (show env "b" * Real.exp (env "c" + env "d" * w) = env "b" *
            1 by linear_combination h)
      rw [Section06_07_09.real_cosh_eq_exp_add_inv, h1]
      norm_num
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hEw := hDE w (hD w hw)
    simp [Defined, eval, FieldInterpretation.real, hkm, hm0, Toolkit.intValue_real_neg_one, hEw]
  · filter_upwards with w
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, em1, hm1', hb, hf, hm1]
  · simp only [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m * Real.exp (env "c" + env "d" * t) *
        (env "a" + env "b" * Real.exp (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.result) = fun w => -(env "e" + env "f" * w) ^ (m + 1) *
        ((env "b")⁻¹ * (env "f")⁻¹ * (env "m" + 1)⁻¹) + 2 * Φ "I1" w := by
      funext w
      simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, em1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * Real.sinh (env "c" + env "d" * t) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
    have hPp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (Or.inr (by omega))) hPd
    refine ((hPp.neg.mul_const _).add (hΦ'.const_mul 2)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hDt := hD t hF.self_of_nhds
    have hEt := hDE t hDt
    rw [(intValue?_eq_some_iff _ _).1 hkm] at hm1 ⊢
    push_cast
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize hC : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Cz at hDt ⊢
    generalize hA : env "a" + env "b" * Real.exp (env "c" + env "d" * t) = Az at hEt ⊢
    field_simp
    rw [← hC, ← hA, Section06_07_09.real_sinh_eq_exp_sub_inv, Section06_07_09.real_cosh_eq_exp_add_inv]
    have hE := Real.exp_ne_zero (env "c" + env "d" * t)
    generalize Real.exp (env "c" + env "d" * t) = E at hE ⊢
    field_simp
    rcases hpm with ha | ha <;> rw [ha] <;> ring

theorem rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.conditions rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.result rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.integrals
  intro env hc t hF
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1))
      (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  have hpm : env "a" = env "b" ∨ env "a" = -env "b" := by
    have : (env "a" - env "b") * (env "a" + env "b") = 0 := by linear_combination hab
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m")
    (.int 1))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
  have hb : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hm1 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hm1' : ¬ m + 1 < 0 := by omega
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hm0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  have hDE : ∀ w, env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 →
      env "a" + env "b" * Complex.exp (env "c" + env "d" * w) ≠ 0 := by
    intro w hw h
    apply hw
    rcases hpm with ha | ha <;> rw [ha] at h ⊢
    · have h1 : Complex.exp (env "c" + env "d" * w) = -1 :=
        mul_left_cancel₀ hb (show env "b" * Complex.exp (env "c" + env "d" * w) = env "b" *
            (-1) by linear_combination h)
      rw [Section06_07_09.complex_cosh_eq_exp_add_inv, h1]
      norm_num
    · have h1 : Complex.exp (env "c" + env "d" * w) = 1 :=
        mul_left_cancel₀ hb (show env "b" * Complex.exp (env "c" + env "d" * w) = env "b" *
            1 by linear_combination h)
      rw [Section06_07_09.complex_cosh_eq_exp_add_inv, h1]
      norm_num
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hEw := hDE w (hD w hw)
    simp [Defined, eval, FieldInterpretation.complex, hkm, hm0, Toolkit.intValue_complex_neg_one, hEw]
  · filter_upwards with w
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, em1, hm1', hb, hf, hm1]
  · simp only [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        Complex.exp (env "c" + env "d" * t) *
        (env "a" + env "b" * Complex.exp (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.result) = fun w => -(env "e" + env "f" * w) ^ (m + 1) *
        ((env "b")⁻¹ * (env "f")⁻¹ * (env "m" + 1)⁻¹) + 2 * Φ "I1" w := by
      funext w
      simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, em1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * Complex.sinh (env "c" + env "d" * t) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
    have hPp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (Or.inr (by omega))) hPd
    refine ((hPp.neg.mul_const _).add (hΦ'.const_mul 2)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hDt := hD t hF.self_of_nhds
    have hEt := hDE t hDt
    rw [(intValue?_eq_some_iff _ _).1 hkm] at hm1 ⊢
    push_cast
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize hC : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Cz at hDt ⊢
    generalize hA : env "a" + env "b" * Complex.exp (env "c" + env "d" * t) = Az at hEt ⊢
    field_simp
    rw [← hC, ← hA, Section06_07_09.complex_sinh_eq_exp_sub_inv, Section06_07_09.complex_cosh_eq_exp_add_inv]
    have hE := Complex.exp_ne_zero (env "c" + env "d" * t)
    generalize Complex.exp (env "c" + env "d" * t) = E at hE ⊢
    field_simp
    rcases hpm with ha | ha <;> rw [ha] <;> ring

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction_holds_complex_integer_exponents : rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction, rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h2 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction_holds_real_integer_exponents : rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction, rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h2 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate_holds_real_integer_exponents
