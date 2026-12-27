module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules001To024
public import OSR.Toolkit.LinearCombinationFunctions
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion_holds_real_integer_exponents : rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.conditions rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.body rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.result rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at h2
    have := (intValue?_eq_some_iff _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, RealFunctions.sech, RealFunctions.csch, hch, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, RealFunctions.sech, RealFunctions.csch, hch, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
    have hC0 : Real.cosh (env "a" + env "b" * t) ≠ 0 := hch _
    have hB : Real.cosh (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto
    rw [show Real.tanh (env "a" + env "b" * t) ^ kp = Real.tanh (env "a" + env "b" * t) ^ (kp - 2) * Real.tanh (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.tanh (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.tanh_eq_sinh_div_cosh] at ⊢
    try generalize Real.cosh (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sinh (env "a" + env "b" * t) = S at *
    generalize Real.cosh (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (M*Q) * hrel

theorem rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion_holds_real_integer_exponents : rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.conditions rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.body rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.result rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at h2
    have := (intValue?_eq_some_iff _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sech, RealFunctions.csch, hch, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sech, RealFunctions.csch, hch, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
    have hC0 : Real.cosh (env "a" + env "b" * t) ≠ 0 := hch _
    have hB : Real.cosh (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto
    rw [show Real.tanh (env "a" + env "b" * t) ^ kp = Real.tanh (env "a" + env "b" * t) ^ (kp - 2) * Real.tanh (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.tanh (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.tanh_eq_sinh_div_cosh] at ⊢
    try generalize Real.cosh (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sinh (env "a" + env "b" * t) = S at *
    generalize Real.cosh (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (M*Q/P) * hrel

theorem rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion_holds_real_integer_exponents : rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.conditions rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.body rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.result rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at h2
    have := (intValue?_eq_some_iff _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, RealFunctions.sech, RealFunctions.csch, hch, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, RealFunctions.sech, RealFunctions.csch, hch, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
    have hC0 : Real.cosh (env "a" + env "b" * t) ≠ 0 := hch _
    have hS0 : Real.sinh (env "a" + env "b" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; tauto
    have hB : Real.sinh (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto
    rw [show RealFunctions.coth (env "a" + env "b" * t) ^ kp = RealFunctions.coth (env "a" + env "b" * t) ^ (kp - 2) * RealFunctions.coth (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize RealFunctions.coth (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at ⊢
    try generalize Real.sinh (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sinh (env "a" + env "b" * t) = S at *
    generalize Real.cosh (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q) * hrel

theorem rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion_holds_real_integer_exponents : rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.conditions rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.body rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.result rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at h2
    have := (intValue?_eq_some_iff _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sech, RealFunctions.csch, hch, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sech, RealFunctions.csch, hch, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
    have hC0 : Real.cosh (env "a" + env "b" * t) ≠ 0 := hch _
    have hS0 : Real.sinh (env "a" + env "b" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; tauto
    have hB : Real.sinh (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto
    rw [show RealFunctions.coth (env "a" + env "b" * t) ^ kp = RealFunctions.coth (env "a" + env "b" * t) ^ (kp - 2) * RealFunctions.coth (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize RealFunctions.coth (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at ⊢
    try generalize Real.sinh (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sinh (env "a" + env "b" * t) = S at *
    generalize Real.cosh (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q/P) * hrel

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.6 #10: splitting into two integrals. -/
theorem rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.conditions
      rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.body rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.result
      rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.tanh (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add (h2.fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.tanh (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.tanh (a + b * t)) p /
    (I.fn UnaryOperation.tanh (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t) * (I.fn UnaryOperation.cosh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t) * (I.fn UnaryOperation.cosh (a + b * t))⁻¹) p = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion_holds_real : rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.HoldsForAllExponents .real :=
  rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion_holds_complex : rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 6.7.6 #11: splitting into two integrals. -/
theorem rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.conditions
      rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.body rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.result
      rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tanh_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.tanh (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add (h2.fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.tanh (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.tanh (a + b * t)) p /
    (I.fn UnaryOperation.tanh (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sech (a + b * t)) (n + 2) = P.pow (I.fn UnaryOperation.sech (a + b * t)) n *
    (I.fn UnaryOperation.sech (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t) * (I.fn UnaryOperation.cosh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t) * (I.fn UnaryOperation.cosh (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (a + b * t))⁻¹) n = W4 at *
  have hsc4 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W5 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion_holds_real : rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.HoldsForAllExponents .real :=
  rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion_holds_complex : rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 6.7.6 #12: splitting into two integrals. -/
theorem rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.conditions
      rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.body rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.result
      rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.coth (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.coth (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.coth (a + b * t)) p /
    (I.fn UnaryOperation.coth (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) p = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion_holds_real : rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.HoldsForAllExponents .real :=
  rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion_holds_complex : rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 6.7.6 #13: splitting into two integrals. -/
theorem rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.conditions
      rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.body rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.result
      rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.coth (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.coth (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.coth (a + b * t)) p /
    (I.fn UnaryOperation.coth (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.csch (a + b * t)) (n + 2) = P.pow (I.fn UnaryOperation.csch (a + b * t)) n *
    (I.fn UnaryOperation.csch (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (a + b * t))⁻¹) n = W4 at *
  have hsc4 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W5 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion_holds_real : rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.HoldsForAllExponents .real :=
  rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion_holds_complex : rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting.conditions rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting.body rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting.result rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨h1, h2, -⟩, h3, -⟩ := hF
  have hs := L.fn.csch_ne _ h2
  have hc := L.fn.sech_ne _ h3
  have h4 : I.fn .sinh (2 * a + 2 * b * x) =
      2 * (I.fn .sinh (a + b * x) * I.fn .cosh (a + b * x)) := by
    rw [show 2 * a + 2 * b * x = a + b * x + (a + b * x) by ring, L.sinh_add]
    ring
  have h5 : I.fn .sinh (2 * a + 2 * b * x) ≠ 0 :=
    h4 ▸ mul_ne_zero two_ne_zero (mul_ne_zero hs hc)
  simp only [L.fn.csch_eq, L.fn.sech_eq]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (inv_ne_zero hs) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (inv_ne_zero hc) rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (inv_ne_zero h5) rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  rw [p1.2, p2.2, p3.2, p4.2, h4]
  refine ⟨⟨h1, L.fn.csch_of _ h5, h4 ▸ p3.1⟩, p4.1, ?_⟩
  rw [mul_inv, mul_inv, mul_zpow, mul_zpow, inv_zpow (2 : 𝕜)]
  have h6 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  field_simp

theorem rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting_holds_real : rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting.HoldsForAllExponents .real := rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting_holds_complex : rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

end

end OSR.Rubi
