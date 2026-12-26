module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
import Mathlib.Tactic.Linter.Style

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.conditions rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.body rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.result rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℝ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p] at ht
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℝ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Real.hasDerivAt_sin _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul (-(env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Real.sin (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Real.sin (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Real.cos (env "a" + env "b" * t ^ kn) = C
      generalize Real.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (-((kp : _) * Q * C * env "b")) * hkey

theorem rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.conditions rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.body rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.result rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℂ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p] at ht
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℂ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Complex.hasDerivAt_sin _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul (-(env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Complex.sin (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Complex.sin (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Complex.cos (env "a" + env "b" * t ^ kn) = C
      generalize Complex.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (-((kp : _) * Q * C * env "b")) * hkey

theorem rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.conditions rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.body rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.result rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℝ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p] at ht
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℝ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Real.hasDerivAt_cos _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul ((env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Real.cos (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Real.cos (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Real.sin (env "a" + env "b" * t ^ kn) = C
      generalize Real.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (((kp : _) * Q * C * env "b")) * hkey

theorem rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.conditions rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.body rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.result rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℂ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p] at ht
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℂ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Complex.hasDerivAt_cos _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul ((env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Complex.cos (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Complex.cos (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Complex.sin (env "a" + env "b" * t ^ kn) = C
      generalize Complex.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (((kp : _) * Q * C * env "b")) * hkey

end

end OSR.Rubi
