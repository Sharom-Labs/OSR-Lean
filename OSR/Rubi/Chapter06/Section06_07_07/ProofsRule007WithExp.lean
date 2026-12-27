module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.LocallyInteger
import OSR.Toolkit.MiscellaneousHyperbolic

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_holds_real_integer_exponents : rubi06_07_07Rule007ExpTimesSinhPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_07Rule007ExpTimesSinhPowerReduction.conditions rubi06_07_07Rule007ExpTimesSinhPowerReduction.body rubi06_07_07Rule007ExpTimesSinhPowerReduction.result rubi06_07_07Rule007ExpTimesSinhPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n6 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n7 : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n8 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.real] using hn⟩
  have hcb := Toolkit.slope_eq_zero_of_eventually_intValue hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkn] at hcn
  have hkb : kn < -1 := by exact_mod_cast hcn
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkn] at hcm
  have hk2 : kn ≠ -2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hu0 : ¬ (env "d" + env "e" * w) = 0 := hw.2 (by omega)
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hu0 : ¬ (env "d" + env "e" * w) = 0 := hw.2 (by omega)
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sinh _).comp t hu
    have hC := (Real.hasDerivAt_cosh _).comp t hu
    have hB : Real.sinh (env "d" + env "e" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; exact ht.2 (by omega) h
    have hP := (hasDerivAt_zpow (kn + 1) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℝ) + 2 ≠ 0 := by norm_cast; omega
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.sinh (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.sinh (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℝ) + 1)) * hr

end

section
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_holds_complex_integer_exponents : rubi06_07_07Rule007ExpTimesSinhPowerReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_07Rule007ExpTimesSinhPowerReduction.conditions rubi06_07_07Rule007ExpTimesSinhPowerReduction.body rubi06_07_07Rule007ExpTimesSinhPowerReduction.result rubi06_07_07Rule007ExpTimesSinhPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkn] at hcn
  have hkb : kn < -1 := by exact_mod_cast hcn
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Condition.Holds, Defined, eval, hkn] at hcm
  have hk2 : kn ≠ -2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.complex, hk_n, n4, hlin, hk0] at hw ⊢
    have hu0 : Complex.sinh (env "d" + env "e" * w) ≠ 0 := hw.2 (by omega)
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n3, n4, hlin, hk0] at hw ⊢
    have hu0 : Complex.sinh (env "d" + env "e" * w) ≠ 0 := hw.2 (by omega)
    tauto
  · simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n3, n4, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hB : Complex.sinh (env "d" + env "e" * t) ≠ 0 := ht.2 (by omega)
    have hP := (hasDerivAt_zpow (kn + 1) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℂ) + 2 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_ofNat]
    have hP0 : Complex.sinh (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Complex.sinh (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℂ) + 1)) * hr

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section06_07_07.complex_sinh_one_ne_zero : Complex.sinh 1 ≠ 0 := by
  have h : Complex.sinh 1 = ((Real.sinh 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact_mod_cast (Real.sinh_pos_iff.2 one_pos).ne'

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- With `e = 0` the result of 6.7.7 #7 divides by zero, while the integrand can be defined. -/
theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
  (env : String → 𝕜)
    (hcs : ∀ c ∈ rubi06_07_07Rule007ExpTimesSinhPowerReduction.conditions, ConditionHoldsWithPowers I P env c) (he : env "e" = 0)
    (hF : ∀ᶠ v in 𝓝 (0 : 𝕜), DefinedWithPowers I P (Function.update env "x" v)
      rubi06_07_07Rule007ExpTimesSinhPowerReduction.body) :
    ¬ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule007ExpTimesSinhPowerReduction.conditions
      rubi06_07_07Rule007ExpTimesSinhPowerReduction.body rubi06_07_07Rule007ExpTimesSinhPowerReduction.result
      rubi06_07_07Rule007ExpTimesSinhPowerReduction.integrals := by
  intro h
  have h0 : ¬P.powDefined (0 : 𝕜) (-1) := fun h => K.ne_zero _ _ h rfl
  have h1 := ((h env hcs 0 hF).2 (fun _ v => evalWithPowers I P (Function.update env "x" 0)
    (rubi06_07_07Rule007ExpTimesSinhPowerReduction.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_singleton] at hi
      subst hi
      simpa [rubi06_07_07Rule007ExpTimesSinhPowerReduction] using (hasDerivAt_id' (0 : 𝕜)).const_mul
        _)).1.self_of_nhds
  simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, he, h0] at h1

/-- 6.7.7 #7 fails at `F = 2`, `b = c = 1`, `d = 1`, `n = -3`, `a = e = 0`: the result divides by
`e`. -/
theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_real : ¬rubi06_07_07Rule007ExpTimesSinhPowerReduction.HoldsForAllExponents .real := by
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then -3 else 0
  refine rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real env ?_ (by simp [env]) ?_
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℝ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨⟨i2, Or.inl (i2.imp fun _ h => h.1)⟩, Or.inl (i2.imp fun _ h => h.1)⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.real.powDefined 2 v := Or.inl two_pos
    have hz : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.2 one_pos).ne'
    have h3 := PowerDerivativeLaws.real.int_defined _ (-3) hz
    push_cast at h3
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.real]
    exact ⟨h2, h3⟩

/-- 6.7.7 #7 fails over `ℂ` at `F = 2`, `b = c = 1`, `d = 1`, `n = -3`, `a = e = 0`: the result
  divides by
`e`. -/
theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_off_all_cuts : ¬rubi06_07_07Rule007ExpTimesSinhPowerReduction.HoldsOffAllCuts .complex := by
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then -3 else 0
  refine rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex env ?_ (by simp [env]) ?_
  · have hl : Complex.log 2 ≠ 0 := Toolkit.complex_log_two_ne_zero
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨⟨i2, Or.inl (i2.imp fun _ h => h.1)⟩, Or.inl (i2.imp fun _ h => h.1)⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hz : Complex.sinh 1 ≠ 0 := Section06_07_07.complex_sinh_one_ne_zero
    have h3 := PowerDerivativeLaws.complex.int_defined _ (-3) hz
    push_cast at h3
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.complex]
    exact ⟨h2, h3⟩

end

end OSR.Rubi
