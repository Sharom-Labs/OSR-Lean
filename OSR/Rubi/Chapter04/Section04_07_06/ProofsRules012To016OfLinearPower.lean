module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules001To024
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_real_integer_exponents : rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.conditions rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.body rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.result rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion])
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
  · simp only [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto)
  · exact Eventually.of_forall fun w => by simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
    have hB : Real.sin (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto
    rw [show Real.cot (env "a" + env "b" * t) ^ kp = Real.cot (env "a" + env "b" * t) ^ (kp - 2) * Real.cot (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.cot (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.cot_eq_cos_div_sin] at ⊢
    try generalize Real.sin (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sin (env "a" + env "b" * t) = S at *
    generalize Real.cos (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q) * hrel

theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_real_integer_exponents : rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.conditions rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.body rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.result rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion])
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
  · simp only [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto)
  · exact Eventually.of_forall fun w => by simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
    have hB : Real.sin (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto
    rw [show Real.cot (env "a" + env "b" * t) ^ kp = Real.cot (env "a" + env "b" * t) ^ (kp - 2) * Real.cot (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.cot (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.cot_eq_cos_div_sin] at ⊢
    try generalize Real.sin (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sin (env "a" + env "b" * t) = S at *
    generalize Real.cos (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q/P) * hrel

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.7.6 #14: `csc θ sec θ = 2 csc (2 θ)`. -/
theorem rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting_holds_real : rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.conditions
    rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.body rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.result
      rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [Toolkit.real_pow_defined_iff] at *
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (FieldInterpretation.real.toInt?_eq _ _).1 hk
  have hz : ∀ u : ℝ, PowerExtension.real.pow u (k : ℝ) = u ^ k := fun u => Real.rpow_intCast u k
  have hs : ∀ x : ℝ, Real.sin (2 * a + 2 * b * x) =
      2 * Real.sin (a + b * x) * Real.cos (a + b * x) := by
    intro x
    rw [← Real.sin_two_mul]
    ring_nf
  have hn : ∀ᶠ x in 𝓝 t, Real.sin (2 * a + 2 * b * x) ≠ 0 := by
    filter_upwards [h2, h4] with x h h'
    rw [hs]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h) h'
  refine ⟨⟨h1, hn, hn.mono fun x h => Or.inr ⟨one_div_ne_zero h, k, rfl⟩⟩,
    fun Φ i => ⟨Or.inl two_pos, (i.const_mul _).congr_deriv ?_⟩⟩
  have s0 : Real.sin (a + b * t) ≠ 0 := h2.self_of_nhds
  have c0 : Real.cos (a + b * t) ≠ 0 := h4.self_of_nhds
  change _ * (_ * PowerExtension.real.pow (1 / Real.sin (2 * a + 2 * b * t)) (k : ℝ)) =
    _ * PowerExtension.real.pow (1 / Real.sin (a + b * t)) (k : ℝ) *
      PowerExtension.real.pow (1 / Real.cos (a + b * t)) (k : ℝ)
  have he : (1 / Real.sin (a + b * t)) ^ k * (1 / Real.cos (a + b * t)) ^ k =
      2 ^ k * (1 / Real.sin (2 * a + 2 * b * t)) ^ k := by
    rw [← mul_zpow, ← mul_zpow, hs]
    congr 1
    field_simp
  rw [hz, hz, hz, hz]
  linear_combination (-PowerExtension.real.pow (c + d * t) m) * he

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.6 #12: splitting into two integrals. -/
theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.conditions
      rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.body rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.result
      rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cot (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cot (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.cot (a + b * t)) p /
    (I.fn UnaryOperation.cot (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_real : rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.HoldsForAllExponents .real :=
  rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_complex : rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 4.7.6 #13: splitting into two integrals. -/
theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.conditions
      rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.body rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.result
      rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.cot_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cot (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cot (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.cot (a + b * t)) p /
    (I.fn UnaryOperation.cot (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.csc (a + b * t)) (n + 2) = P.pow (I.fn UnaryOperation.csc (a + b * t)) n *
    (I.fn UnaryOperation.csc (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) n = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_real : rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.HoldsForAllExponents .real :=
  rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_complex : rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi
