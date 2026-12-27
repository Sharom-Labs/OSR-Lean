module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.ExponentialBases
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

theorem rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_real_integer_exponents : rubi06_07_07Rule001ExpTimesSinhClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_07_07Rule001ExpTimesSinhClosedForm.conditions rubi06_07_07Rule001ExpTimesSinhClosedForm.body rubi06_07_07Rule001ExpTimesSinhClosedForm.result
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule001ExpTimesSinhClosedForm, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.real] using hn⟩
  have hcb := Toolkit.slope_eq_zero_of_eventually_intValue hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule001ExpTimesSinhClosedForm, Defined, eval, FieldInterpretation.real, i2, im1, hlin, hk0] at hw ⊢
    first | tauto | (simp_all; done)
  · simp [rubi06_07_07Rule001ExpTimesSinhClosedForm, eval, FieldInterpretation.real, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      first
        | exact (((Real.hasDerivAt_cosh _).comp t hu).const_mul _).mul_const _
        | exact (((Real.hasDerivAt_sinh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_real_integer_exponents : rubi06_07_07Rule002ExpTimesCoshClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_07_07Rule002ExpTimesCoshClosedForm.conditions rubi06_07_07Rule002ExpTimesCoshClosedForm.body rubi06_07_07Rule002ExpTimesCoshClosedForm.result
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule002ExpTimesCoshClosedForm, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.real] using hn⟩
  have hcb := Toolkit.slope_eq_zero_of_eventually_intValue hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule002ExpTimesCoshClosedForm, Defined, eval, FieldInterpretation.real, i2, im1, hlin, hk0] at hw ⊢
    first | tauto | (simp_all; done)
  · simp [rubi06_07_07Rule002ExpTimesCoshClosedForm, eval, FieldInterpretation.real, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      first
        | exact (((Real.hasDerivAt_sinh _).comp t hu).const_mul _).mul_const _
        | exact (((Real.hasDerivAt_cosh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

end

section
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_complex_integer_exponents : rubi06_07_07Rule001ExpTimesSinhClosedForm.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi06_07_07Rule001ExpTimesSinhClosedForm.conditions rubi06_07_07Rule001ExpTimesSinhClosedForm.body rubi06_07_07Rule001ExpTimesSinhClosedForm.result
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule001ExpTimesSinhClosedForm, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule001ExpTimesSinhClosedForm, Defined, eval, FieldInterpretation.complex, i2, im1, hlin, hk0] at hw ⊢
    tauto
  · simp [rubi06_07_07Rule001ExpTimesSinhClosedForm, eval, FieldInterpretation.complex, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      exact (((Complex.hasDerivAt_cosh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_complex_integer_exponents : rubi06_07_07Rule002ExpTimesCoshClosedForm.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi06_07_07Rule002ExpTimesCoshClosedForm.conditions rubi06_07_07Rule002ExpTimesCoshClosedForm.body rubi06_07_07Rule002ExpTimesCoshClosedForm.result
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule002ExpTimesCoshClosedForm, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule002ExpTimesCoshClosedForm, Defined, eval, FieldInterpretation.complex, i2, im1, hlin, hk0] at hw ⊢
    tauto
  · simp [rubi06_07_07Rule002ExpTimesCoshClosedForm, eval, FieldInterpretation.complex, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      exact (((Complex.hasDerivAt_sinh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.7.7 #1: closed form. -/
theorem rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule001ExpTimesSinhClosedForm.conditions
      rubi06_07_07Rule001ExpTimesSinhClosedForm.body rubi06_07_07Rule001ExpTimesSinhClosedForm.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule001ExpTimesSinhClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  clear hb1 hb2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_real : rubi06_07_07Rule001ExpTimesSinhClosedForm.HoldsForAllExponents .real :=
  rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_complex : rubi06_07_07Rule001ExpTimesSinhClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

omit [CharZero 𝕜] in
/-- 6.7.7 #2: closed form. -/
theorem rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule002ExpTimesCoshClosedForm.conditions
      rubi06_07_07Rule002ExpTimesCoshClosedForm.body rubi06_07_07Rule002ExpTimesCoshClosedForm.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule002ExpTimesCoshClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  clear hb1 hb2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_real : rubi06_07_07Rule002ExpTimesCoshClosedForm.HoldsForAllExponents .real :=
  rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_complex : rubi06_07_07Rule002ExpTimesCoshClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

end

end OSR.Rubi
