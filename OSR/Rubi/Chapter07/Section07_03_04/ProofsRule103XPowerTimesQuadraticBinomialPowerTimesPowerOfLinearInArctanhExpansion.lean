module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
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

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_real_integer_exponents : rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.conditions rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.body rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.result rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, hk_m, i2, im1] at h
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_q, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  have hkm : km < 0 := by
    have h := hc (.gt (.int 0) (.var "m")) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_m] at h; exact_mod_cast h
  have hkq : kq < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_q] at h; exact_mod_cast h
  have heq : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h; linear_combination h
  have em2 : intValue? (env "m" + 2) = some (km + 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.body →
      w ≠ 0 ∧ env "d" + env "e" * w ^ 2 ≠ 0 ∧ (kp < 0 → env "a" + env "b" * Real.artanh (env "c" * w) ≠ 0) ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, i2, im1, hkm, show kq < 0 by omega] at h
    tauto
  obtain ⟨ht0, hB, -, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hB; rw [heq, h0]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1, show kq + 1 < 0 by omega] at hw ⊢
      tauto
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hd0]
  · simp only [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d")⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1]
    rw [zpow_add_one₀ hB kq, zpow_add₀ ht0 km 2]
    generalize t ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    generalize (env "d" + env "e" * t ^ 2) ^ kq = Q
    field_simp
    ring

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.body rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.result rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, i2, im1] at h
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, hk_q, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  have hkm : km < 0 := by
    have h := hc (.gt (.int 0) (.var "m")) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_m] at h; exact_mod_cast h
  have hkq : kq < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_q] at h; exact_mod_cast h
  have heq : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h; linear_combination h
  have em2 : intValue? (env "m" + 2) = some (km + 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.body →
      w ≠ 0 ∧ env "d" + env "e" * w ^ 2 ≠ 0 ∧ (kp < 0 → env "a" + env "b" * Real.artanh (env "c" * w) ≠ 0) ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, i2, im1, hkm, show kq < 0 by omega] at h
    tauto
  obtain ⟨ht0, hB, -, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hB; rw [heq, h0]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1, show kq + 1 < 0 by omega] at hw ⊢
      tauto
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hd0]
  · simp only [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d")⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1]
    rw [zpow_add_one₀ hB kq, zpow_add₀ ht0 km 2]
    generalize t ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    generalize (env "d" + env "e" * t ^ 2) ^ kq = Q
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #115: splitting into two integrals. -/
theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.conditions
      rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.body rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.result
      rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, hi2, hl1, hi3, ho1, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W3 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.HoldsForAllExponents .real :=
  rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
