module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.LocallyInteger
import OSR.Toolkit.SampleValues
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_07Rule018ExpTimesCscPowerReduction_holds_real_integer_exponents : rubi04_07_07Rule018ExpTimesCscPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_07Rule018ExpTimesCscPowerReduction.conditions rubi04_07_07Rule018ExpTimesCscPowerReduction.body rubi04_07_07Rule018ExpTimesCscPowerReduction.result rubi04_07_07Rule018ExpTimesCscPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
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
    simp only [rubi04_07_07Rule018ExpTimesCscPowerReduction, Defined] at hw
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
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkn] at hcm
  have hk2 : kn ≠ 2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_07Rule018ExpTimesCscPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, RealFunctions.sec, RealFunctions.csc] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, RealFunctions.sec, RealFunctions.csc] at hw ⊢
    tauto
  · simp only [rubi04_07_07Rule018ExpTimesCscPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2, RealFunctions.sec, RealFunctions.csc] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sin _).comp t hu
    have hC := (Real.hasDerivAt_cos _).comp t hu
    have hB : Real.sin (env "d" + env "e" * t) ≠ 0 := ht.2.1
    have hP := (hasDerivAt_zpow (1 - kn) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv (((((hP.const_mul _).mul hC).mul_const _).neg).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℝ) + -2 ≠ 0 := by norm_cast; omega
    have hr := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.sin (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.sin (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℝ) - 1)) * hr

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- With `e = 0` the result of 4.7.7 #18 divides by zero, while the integrand can be defined. -/
theorem rubi04_07_07Rule018ExpTimesCscPowerReduction_not_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
  (env : String → 𝕜)
    (hcs : ∀ c ∈ rubi04_07_07Rule018ExpTimesCscPowerReduction.conditions, ConditionHoldsWithPowers I P env c) (he : env "e" = 0)
    (hF : ∀ᶠ v in 𝓝 (0 : 𝕜), DefinedWithPowers I P (Function.update env "x" v)
      rubi04_07_07Rule018ExpTimesCscPowerReduction.body) :
    ¬ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule018ExpTimesCscPowerReduction.conditions
      rubi04_07_07Rule018ExpTimesCscPowerReduction.body rubi04_07_07Rule018ExpTimesCscPowerReduction.result
      rubi04_07_07Rule018ExpTimesCscPowerReduction.integrals := by
  intro h
  have h0 : ¬P.powDefined (0 : 𝕜) (-1) := fun h => K.ne_zero _ _ h rfl
  have h1 := ((h env hcs 0 hF).2 (fun _ v => evalWithPowers I P (Function.update env "x" 0)
    (rubi04_07_07Rule018ExpTimesCscPowerReduction.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [rubi04_07_07Rule018ExpTimesCscPowerReduction, List.mem_singleton] at hi
      subst hi
      simpa [rubi04_07_07Rule018ExpTimesCscPowerReduction] using (hasDerivAt_id' (0 : 𝕜)).const_mul
        _)).1.self_of_nhds
  simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, he, h0] at h1

/-- 4.7.7 #18 fails at `F = 2`, `b = c = 1`, `d = 1`, `n = 3`, `a = e = 0`: the result divides by
`e`. -/
theorem rubi04_07_07Rule018ExpTimesCscPowerReduction_not_holds_real : ¬rubi04_07_07Rule018ExpTimesCscPowerReduction.HoldsForAllExponents .real := by
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then 3 else 0
  refine rubi04_07_07Rule018ExpTimesCscPowerReduction_not_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real env ?_ (by simp [env]) ?_
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℝ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.real.powDefined 2 v := Or.inl two_pos
    have hs : Real.sin 1 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
    have hz : 1 / Real.sin 1 ≠ 0 := one_div_ne_zero hs
    have h3 := PowerDerivativeLaws.real.int_defined _ (3) hz
    push_cast at h3
    simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.real, RealFunctions.csc]
    exact ⟨h2, hs, by simpa using h3⟩

/-- 4.7.7 #18 fails over `ℂ` at `F = 2`, `b = c = 1`, `d = 1`, `n = 3`, `a = e = 0`: the result
  divides by
`e`. -/
theorem rubi04_07_07Rule018ExpTimesCscPowerReduction_not_holds_off_all_cuts : ¬rubi04_07_07Rule018ExpTimesCscPowerReduction.HoldsOffAllCuts .complex :=
  by
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then 3 else 0
  refine rubi04_07_07Rule018ExpTimesCscPowerReduction_not_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex env ?_ (by simp [env])
    ?_
  · have hl : Complex.log 2 ≠ 0 := Toolkit.complex_log_two_ne_zero
    simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hs : Complex.sin 1 ≠ 0 := Toolkit.complex_sin_one_ne_zero
    have hz : 1 / Complex.sin 1 ≠ 0 := one_div_ne_zero hs
    have h3 := PowerDerivativeLaws.complex.int_defined _ (3) hz
    push_cast at h3
    simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.complex,
      ComplexFunctions.csc]
    exact ⟨h2, hs, by simpa using h3⟩

end

end OSR.Rubi
