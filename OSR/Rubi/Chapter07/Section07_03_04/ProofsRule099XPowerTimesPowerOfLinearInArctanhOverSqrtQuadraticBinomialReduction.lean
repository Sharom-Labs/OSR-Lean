module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction_holds_real_integer_exponents : rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.conditions rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.body rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.result rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have he : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h
    linear_combination h
  rcases hk : intValue? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, Defined, eval, FieldInterpretation.real, hk, i2, im1] at h
  rcases hkm : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, Defined, eval, FieldInterpretation.real, hk, hkm, i2, im1] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hk0 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_p] at h
    exact_mod_cast h
  have hkm0 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_m] at h
    exact_mod_cast h
  have hm1 : (km : ℝ) + 1 ≠ 0 := by
    have : (km + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hm1' : env "m" + 1 ≠ 0 := by rw [h_m]; exact hm1
  have ep : intValue? (env "p" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep' : intValue? (env "p" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (km + 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.body →
      -1 < env "c" * w ∧ env "c" * w < 1 ∧ 0 < (env "d" + env "e" * w ^ 2) ∧ env "f" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, Defined, eval, FieldInterpretation.real, hk, hkm, i2, im1, show ¬ k < 0 by omega, show km < 0 by omega] at h
    have hsq : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    have hle : 0 ≤ (env "d" + env "e" * w ^ 2) := by tauto
    have hlt : 0 < (env "d" + env "e" * w ^ 2) := lt_of_le_of_ne hle (fun h0 => hsq (by rw [← h0, Real.sqrt_zero]))
    tauto
  obtain ⟨hd1, hd2, hQ, hf0, ht0⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; rw [he, h0] at hQ; simp at hQ
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      have hs := Real.sqrt_ne_zero'.2 (hb.2.2.1)
      have hle := (hb.2.2.1).le
      simp [Defined, eval, FieldInterpretation.real, hk, i2, im1, ep, ep', em1, em2, show ¬ k - 1 < 0 by omega, show ¬ k < 0 by omega]
      first | done | tauto
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hle := (hb.2.2.1).le
    simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk, i2, im1, em1, show ¬ k < 0 by omega, hd0, hm1']
    first | done | tauto
  · simp only [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (km + 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ1 using 1; simp [eval, FieldInterpretation.real, hk, i2, im1, ep, ep', em1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (km + 2) * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ2 using 1; simp [eval, FieldInterpretation.real, hk, i2, im1, em2]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.result) =
        fun w => (env "f" * w) ^ (km + 1) * Real.sqrt (env "d" + env "e" * w ^ 2) * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (env "d" * env "f" * (env "m" + 1))⁻¹
          + -1 * env "b" * env "c" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w
          + 1 * env "c" ^ 2 * (env "m" + 2) * (env "f" ^ 2 * (env "m" + 1))⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk, i2, im1, em1]
      try ring1
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.body = (env "f" * t) ^ km * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, eval, FieldInterpretation.real, hk, hkm, i2, im1]
    rw [hfun, hEF]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
    have hq := hQd.sqrt hQ.ne'
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hfx : HasDerivAt (fun w => env "f" * w) (env "f") t := by
      simpa using (hasDerivAt_id t).const_mul (env "f")
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hMk := (hasDerivAt_zpow k _ (Or.inr hk0.le)).comp t hM
    have hX := (hasDerivAt_zpow (km + 1) _ (Or.inl hft)).comp t hfx
    refine (((((hX.mul hq).mul hMk).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id, mul_one, add_sub_cancel_right]
    have hD1 : (1 - (env "c" * t) ^ 2) ≠ 0 := (by nlinarith)
    have hD1' : (1 - env "c" ^ 2 * t ^ 2) ≠ 0 := by rw [show (1 - env "c" ^ 2 * t ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    have hD1'' : (1 - t ^ 2 * env "c" ^ 2) ≠ 0 := by rw [show (1 - t ^ 2 * env "c" ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    rw [show (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) by
      rw [← Toolkit.real_zpow_succ_of_nonneg _ _ (by omega)]; congr 1; ring,
      zpow_add₀ hft km 2, zpow_add_one₀ hft km, h_p, h_m]
    have hq2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = (env "d" + env "e" * t ^ 2) := Real.sq_sqrt hQ.le
    have hq0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hQ
    generalize Real.artanh (env "c" * t) = AT
    generalize (env "a" + env "b" * AT) ^ (k - 1) = Mk
    generalize (env "f" * t) ^ km = X
    rw [he] at hq2 ⊢
    generalize Real.sqrt (env "d" + (-(env "c" ^ 2 * env "d")) * t ^ 2) = q at hq2 hq0 ⊢
    have hd : env "d" = q ^ 2 / (1 - (env "c" * t) ^ 2) := by
      rw [eq_div_iff hD1]; linear_combination -hq2
    rw [hd]
    push_cast
    have hm1x : 1 + (km : ℝ) ≠ 0 := by rw [add_comm]; exact hm1
    field_simp
    first | ring1 | (push_cast; ring1) | (simp only [Int.cast_add, Int.cast_one]; ring1)

theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.conditions rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.body rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.result rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have he : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h
    linear_combination h
  rcases hk : intValue? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk, i2, im1] at h
  rcases hkm : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk, hkm, i2, im1] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hk0 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_p] at h
    exact_mod_cast h
  have hkm0 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_m] at h
    exact_mod_cast h
  have hm1 : (km : ℝ) + 1 ≠ 0 := by
    have : (km + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hm1' : env "m" + 1 ≠ 0 := by rw [h_m]; exact hm1
  have ep : intValue? (env "p" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep' : intValue? (env "p" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (km + 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.body →
      -1 < env "c" * w ∧ env "c" * w < 1 ∧ 0 < (env "d" + env "e" * w ^ 2) ∧ env "f" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk, hkm, i2, im1, show ¬ k < 0 by omega, show km < 0 by omega] at h
    have hsq : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    have hle : 0 ≤ (env "d" + env "e" * w ^ 2) := by tauto
    have hlt : 0 < (env "d" + env "e" * w ^ 2) := lt_of_le_of_ne hle (fun h0 => hsq (by rw [← h0, Real.sqrt_zero]))
    tauto
  obtain ⟨hd1, hd2, hQ, hf0, ht0⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; rw [he, h0] at hQ; simp at hQ
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      have hs := Real.sqrt_ne_zero'.2 (hb.2.2.1)
      have hle := (hb.2.2.1).le
      simp [Defined, eval, FieldInterpretation.real, hk, i2, im1, ep, ep', em1, em2, show ¬ k - 1 < 0 by omega, show ¬ k < 0 by omega]
      first | done | tauto
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hle := (hb.2.2.1).le
    simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk, i2, im1, em1, show ¬ k < 0 by omega, hd0, hm1']
    first | done | tauto
  · simp only [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (km + 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ1 using 1; simp [eval, FieldInterpretation.real, hk, i2, im1, ep, ep', em1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (km + 2) * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ2 using 1; simp [eval, FieldInterpretation.real, hk, i2, im1, em2]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.result) =
        fun w => (env "f" * w) ^ (km + 1) * Real.sqrt (env "d" + env "e" * w ^ 2) * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (env "d" * env "f" * (env "m" + 1))⁻¹
          + -1 * env "b" * env "c" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w
          + 1 * env "c" ^ 2 * (env "m" + 2) * (env "f" ^ 2 * (env "m" + 1))⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk, i2, im1, em1]
      try ring1
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.body = (env "f" * t) ^ km * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, eval, FieldInterpretation.real, hk, hkm, i2, im1]
    rw [hfun, hEF]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
    have hq := hQd.sqrt hQ.ne'
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hfx : HasDerivAt (fun w => env "f" * w) (env "f") t := by
      simpa using (hasDerivAt_id t).const_mul (env "f")
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hMk := (hasDerivAt_zpow k _ (Or.inr hk0.le)).comp t hM
    have hX := (hasDerivAt_zpow (km + 1) _ (Or.inl hft)).comp t hfx
    refine (((((hX.mul hq).mul hMk).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id, mul_one, add_sub_cancel_right]
    have hD1 : (1 - (env "c" * t) ^ 2) ≠ 0 := (by nlinarith)
    have hD1' : (1 - env "c" ^ 2 * t ^ 2) ≠ 0 := by rw [show (1 - env "c" ^ 2 * t ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    have hD1'' : (1 - t ^ 2 * env "c" ^ 2) ≠ 0 := by rw [show (1 - t ^ 2 * env "c" ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    rw [show (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) by
      rw [← Toolkit.real_zpow_succ_of_nonneg _ _ (by omega)]; congr 1; ring,
      zpow_add₀ hft km 2, zpow_add_one₀ hft km, h_p, h_m]
    have hq2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = (env "d" + env "e" * t ^ 2) := Real.sq_sqrt hQ.le
    have hq0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hQ
    generalize Real.artanh (env "c" * t) = AT
    generalize (env "a" + env "b" * AT) ^ (k - 1) = Mk
    generalize (env "f" * t) ^ km = X
    rw [he] at hq2 ⊢
    generalize Real.sqrt (env "d" + (-(env "c" ^ 2 * env "d")) * t ^ 2) = q at hq2 hq0 ⊢
    have hd : env "d" = q ^ 2 / (1 - (env "c" * t) ^ 2) := by
      rw [eq_div_iff hD1]; linear_combination -hq2
    rw [hd]
    push_cast
    have hm1x : 1 + (km : ℝ) ≠ 0 := by rw [add_comm]; exact hm1
    field_simp
    first | ring1 | (push_cast; ring1) | (simp only [Int.cast_add, Int.cast_one]; ring1)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #111: splitting into two integrals. -/
theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.conditions
      rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.body rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.result
      rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hl1, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬m + 1 = 0 := by grind
  have hg4 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbd.self_of_nhds hbeu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v))
    hbc.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
