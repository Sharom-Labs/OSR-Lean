module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_real_integer_exponents : rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.conditions rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.body rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.result rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    tauto
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := by nlinarith
    rw [this]; ring
  have hn1 : 1 < kn := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    exact_mod_cast h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    tauto
  · simp only [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    have hCne : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ kn - 2)
    have e1 : Real.sinh (env "c" + env "d" * t) ^ (kn - 2) = Real.sinh (env "c" + env "d" * t) ^ j := by rw [hj, zpow_natCast]
    have e2 : Real.sinh (env "c" + env "d" * t) ^ kn = Real.sinh (env "c" + env "d" * t) ^ j * Real.sinh (env "c" + env "d" * t) ^ 2 := by
      rw [show kn = ((j + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_add]
    rw [e1, e2]
    generalize Real.sinh (env "c" + env "d" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sinh (env "c" + env "d" * t) = S at *
    generalize Real.cosh (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (M*P*env "a"*env "b") * hrel + (C*M*P) * hab

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_complex_integer_exponents : rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.conditions rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.body rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.result rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.complex, i2, im1, hk_m, hk_n] at h
    tauto
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [← hab]; ring)
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [hab]; ring)
    rw [this]; ring
  have hn1 : 1 < kn := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.complex, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Complex.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    tauto
  · simp only [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Complex.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ kn - 2)
    have e1 : Complex.sinh (env "c" + env "d" * t) ^ (kn - 2) = Complex.sinh (env "c" + env "d" * t) ^ j := by rw [hj, zpow_natCast]
    have e2 : Complex.sinh (env "c" + env "d" * t) ^ kn = Complex.sinh (env "c" + env "d" * t) ^ j * Complex.sinh (env "c" + env "d" * t) ^ 2 := by
      rw [show kn = ((j + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_add]
    rw [e1, e2]
    generalize Complex.sinh (env "c" + env "d" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Complex.sinh (env "c" + env "d" * t) = S at *
    generalize Complex.cosh (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (M*P*env "a"*env "b") * hrel + (C*M*P) * hab

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.9 #8: splitting into two integrals. -/
theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.conditions
      rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.body rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.result
      rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, hl1, he1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (c + d * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (c + d * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sinh (c + d * t)) n /
    (I.fn UnaryOperation.sinh (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 h2 hp1
  generalize P.pow (I.fn UnaryOperation.sinh (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (c + d * t)) n = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * ch1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_real : rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.HoldsForAllExponents .real :=
  rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_complex : rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.9 #7: splitting into two integrals. -/
theorem rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.conditions
      rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.body rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.result
      rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨hi1, hl1, he1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (c + d * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (c + d * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.cosh (c + d * t)) n /
    (I.fn UnaryOperation.cosh (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  generalize P.pow (I.fn UnaryOperation.cosh (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (c + d * t)) n = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sh1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion_holds_complex : rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
