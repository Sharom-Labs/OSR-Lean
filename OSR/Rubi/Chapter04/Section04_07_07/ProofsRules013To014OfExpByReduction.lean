module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LocallyInteger
import OSR.Toolkit.NonzeroLinears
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

theorem rubi04_07_07Rule013ExpTimesSecPowerReduction_holds_real_integer_exponents : rubi04_07_07Rule013ExpTimesSecPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_07Rule013ExpTimesSecPowerReduction.conditions rubi04_07_07Rule013ExpTimesSecPowerReduction.body rubi04_07_07Rule013ExpTimesSecPowerReduction.result rubi04_07_07Rule013ExpTimesSecPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_07Rule013ExpTimesSecPowerReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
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
    simp only [rubi04_07_07Rule013ExpTimesSecPowerReduction, Defined] at hw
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
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_07Rule013ExpTimesSecPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_07Rule013ExpTimesSecPowerReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, RealFunctions.sec, RealFunctions.csc] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_07_07Rule013ExpTimesSecPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, RealFunctions.sec, RealFunctions.csc] at hw ⊢
    tauto
  · simp only [rubi04_07_07Rule013ExpTimesSecPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_07Rule013ExpTimesSecPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2, RealFunctions.sec, RealFunctions.csc] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sin _).comp t hu
    have hC := (Real.hasDerivAt_cos _).comp t hu
    have hB : Real.cos (env "d" + env "e" * t) ≠ 0 := ht.2.1
    have hP := (hasDerivAt_zpow (-1 + -kn) _ (Or.inl hB)).comp t hC
    refine HasDerivAt.congr_deriv (((((hP.const_mul _).mul hS).mul_const _).neg).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.cos (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.cos (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (-K*((kn:ℝ) + 1)) * hr

theorem rubi04_07_07Rule014ExpTimesCscPowerReduction_holds_real_integer_exponents : rubi04_07_07Rule014ExpTimesCscPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_07Rule014ExpTimesCscPowerReduction.conditions rubi04_07_07Rule014ExpTimesCscPowerReduction.body rubi04_07_07Rule014ExpTimesCscPowerReduction.result rubi04_07_07Rule014ExpTimesCscPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_07Rule014ExpTimesCscPowerReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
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
    simp only [rubi04_07_07Rule014ExpTimesCscPowerReduction, Defined] at hw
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
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_07Rule014ExpTimesCscPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_07Rule014ExpTimesCscPowerReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, RealFunctions.sec, RealFunctions.csc] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_07_07Rule014ExpTimesCscPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, RealFunctions.sec, RealFunctions.csc] at hw ⊢
    tauto
  · simp only [rubi04_07_07Rule014ExpTimesCscPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_07Rule014ExpTimesCscPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2, RealFunctions.sec, RealFunctions.csc] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sin _).comp t hu
    have hC := (Real.hasDerivAt_cos _).comp t hu
    have hB : Real.sin (env "d" + env "e" * t) ≠ 0 := ht.2.1
    have hP := (hasDerivAt_zpow (-1 + -kn) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv ((((hP.const_mul _).mul hC).mul_const _).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.sin (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.sin (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (-K*((kn:ℝ) + 1)) * hr

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.7 #13: raising `n` by 2. -/
theorem rubi04_07_07Rule013ExpTimesSecPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule013ExpTimesSecPowerReduction.conditions
      rubi04_07_07Rule013ExpTimesSecPowerReduction.body rubi04_07_07Rule013ExpTimesSecPowerReduction.result
      rubi04_07_07Rule013ExpTimesSecPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_07Rule013ExpTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sec (d + e * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sec (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sec (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.sec (d + e * t)) n *
    (I.fn UnaryOperation.sec (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sec (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.sec (d + e * t)) n *
    (I.fn UnaryOperation.sec (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  simp only [fc.sec_eq] at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_07Rule013ExpTimesSecPowerReduction_holds_real : rubi04_07_07Rule013ExpTimesSecPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_07Rule013ExpTimesSecPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_07Rule013ExpTimesSecPowerReduction_holds_complex : rubi04_07_07Rule013ExpTimesSecPowerReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi04_07_07Rule013ExpTimesSecPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.7 #14: raising `n` by 2. -/
theorem rubi04_07_07Rule014ExpTimesCscPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule014ExpTimesCscPowerReduction.conditions
      rubi04_07_07Rule014ExpTimesCscPowerReduction.body rubi04_07_07Rule014ExpTimesCscPowerReduction.result
      rubi04_07_07Rule014ExpTimesCscPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_07Rule014ExpTimesCscPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csc (d + e * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csc (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csc (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.csc (d + e * t)) n *
    (I.fn UnaryOperation.csc (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.csc (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.csc (d + e * t)) n *
    (I.fn UnaryOperation.csc (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  simp only [fc.csc_eq] at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_07Rule014ExpTimesCscPowerReduction_holds_real : rubi04_07_07Rule014ExpTimesCscPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_07Rule014ExpTimesCscPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_07Rule014ExpTimesCscPowerReduction_holds_complex : rubi04_07_07Rule014ExpTimesCscPowerReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi04_07_07Rule014ExpTimesCscPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
