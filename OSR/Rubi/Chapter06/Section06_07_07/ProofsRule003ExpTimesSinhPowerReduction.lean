module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LocallyInteger
import OSR.Toolkit.MiscellaneousHyperbolic
import OSR.Toolkit.NonzeroLinears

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

theorem rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_real_integer_exponents : rubi06_07_07Rule003ExpTimesSinhPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_07Rule003ExpTimesSinhPowerReduction.conditions rubi06_07_07Rule003ExpTimesSinhPowerReduction.body rubi06_07_07Rule003ExpTimesSinhPowerReduction.result rubi06_07_07Rule003ExpTimesSinhPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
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
    simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined] at hw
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
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sinh _).comp t hu
    have hC := (Real.hasDerivAt_cosh _).comp t hu
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have e1 : Real.sinh (env "d" + env "e" * t) ^ (kn - 1) = Real.sinh (env "d" + env "e" * t) ^ (kn - 2) * Real.sinh (env "d" + env "e" * t) := by
      rw [show kn - 1 = (kn - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
    have e2 : Real.sinh (env "d" + env "e" * t) ^ kn = Real.sinh (env "d" + env "e" * t) ^ (kn - 2) * Real.sinh (env "d" + env "e" * t) ^ 2 := by
      conv_lhs => rw [show kn = (kn - 2) + 2 by ring]
      rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
    rw [show kn - 1 - 1 = kn - 2 by ring, e1, e2]
    generalize Real.sinh (env "d" + env "e" * t) ^ (kn - 2) = P
    push_cast
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*P*((kn:ℝ) - 1)) * hr

end

section
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_complex_integer_exponents : rubi06_07_07Rule003ExpTimesSinhPowerReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_07Rule003ExpTimesSinhPowerReduction.conditions rubi06_07_07Rule003ExpTimesSinhPowerReduction.body rubi06_07_07Rule003ExpTimesSinhPowerReduction.result rubi06_07_07Rule003ExpTimesSinhPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined] at hw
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
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.complex, hk_n, n2, hlin, hk0] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n1, hlin, hk0] at hw ⊢
    tauto
  · simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n1, n2, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have e1 : Complex.sinh (env "d" + env "e" * t) ^ (kn - 1) = Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) * Complex.sinh (env "d" + env "e" * t) := by
      rw [show kn - 1 = (kn - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
    have e2 : Complex.sinh (env "d" + env "e" * t) ^ kn = Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) * Complex.sinh (env "d" + env "e" * t) ^ 2 := by
      conv_lhs => rw [show kn = (kn - 2) + 2 by ring]
      rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
    rw [show kn - 1 - 1 = kn - 2 by ring, e1, e2]
    generalize Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) = P
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*P*((kn:ℂ) - 1)) * hr

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #3: lowering `n` by 2. -/
theorem rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule003ExpTimesSinhPowerReduction.conditions
      rubi06_07_07Rule003ExpTimesSinhPowerReduction.body rubi06_07_07Rule003ExpTimesSinhPowerReduction.result
      rubi06_07_07Rule003ExpTimesSinhPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d + e * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n /
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n /
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_real : rubi06_07_07Rule003ExpTimesSinhPowerReduction.HoldsForAllExponents .real :=
  rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_complex : rubi06_07_07Rule003ExpTimesSinhPowerReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
