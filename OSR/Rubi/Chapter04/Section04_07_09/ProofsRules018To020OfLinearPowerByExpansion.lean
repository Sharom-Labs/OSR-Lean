module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules001To018OfLinearPowerByExpansion
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules019To031OfLinearPowerByExpansion
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_real_integer_exponents : rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.conditions rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.body rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.result rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Real.cos (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    tauto
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := by nlinarith
    rw [this]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto)
  · filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    tauto
  · simp only [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    have hB : Real.sin (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.sin (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sin (env "c" + env "d" * t) = S at *
    generalize Real.cos (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (-M*env "a"*env "b"/P) * hrel + (-C*M/P) * hab

theorem rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.conditions rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.body rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.result rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : ¬ (env "a" ^ 2 + -env "b" ^ 2 = 0) := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] using h
  have hD0 : env "a" + env "b" * Real.sin (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto)
  · filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    tauto
  · simp only [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    have hB : Real.cos (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.cos (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sin (env "c" + env "d" * t) = S at *
    generalize Real.cos (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (-M*env "b"^2/P) * hrel

theorem rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_real_integer_exponents : rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.conditions rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.body rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.result rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : ¬ (env "a" ^ 2 + -env "b" ^ 2 = 0) := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] using h
  have hD0 : env "a" + env "b" * Real.cos (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto)
  · filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    tauto
  · simp only [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    have hB : Real.sin (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.sin (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sin (env "c" + env "d" * t) = S at *
    generalize Real.cos (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (-M*env "b"^2/P) * hrel

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.9 #18: splitting into two integrals. -/
theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.conditions
      rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.body rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.result
      rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hb2.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csc (c + d * t)) (n + 2) = P.pow (I.fn UnaryOperation.csc (c + d * t)) n *
    (I.fn UnaryOperation.csc (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.csc (c + d * t)) (n + 1) = P.pow (I.fn UnaryOperation.csc (c + d * t)) n *
    (I.fn UnaryOperation.csc (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) n = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz4 : a + b * cs1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_real : rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.HoldsForAllExponents .real :=
  rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_complex : rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi
