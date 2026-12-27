module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules001To017OfTwoPowersOfSinOrCos
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas.DoubleAngle
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.7.4 #11: the derivative of the stated result. -/
theorem rubi04_07_04Rule011TwoSinPowersClosedForm_holds_real : rubi04_07_04Rule011TwoSinPowersClosedForm.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_07_04Rule011TwoSinPowersClosedForm.conditions
    rubi04_07_04Rule011TwoSinPowersClosedForm.body rubi04_07_04Rule011TwoSinPowersClosedForm.result
  intro env hcs t hF
  simp [rubi04_07_04Rule011TwoSinPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_defined_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hc, ⟨hb, hd⟩, hp, hm⟩ := hcs
  have b0 := Toolkit.base_ne_zero_of_neg_one_power id hb
  obtain rfl : d = 2 * b := by
    field_simp at hd
    linarith
  obtain rfl : c = 2 * a := by
    have h : b * (c - 2 * a) = 0 := by linear_combination hc
    linarith [(mul_eq_zero.1 h).resolve_left b0]
  have hV : ∀ᶠ x in 𝓝 t, 0 < g * Real.sin (2 * a + 2 * b * x) := by
    filter_upwards [h2] with x h
    rcases h with h | ⟨-, k, hk⟩
    · exact h
    · exact absurd ((FieldInterpretation.real.toInt?_eq _ _).2 hk) (hp k)
  have v0 := hV.self_of_nhds
  have g0 : g ≠ 0 := left_ne_zero_of_mul v0.ne'
  have m0 : m ≠ 0 := by
    rintro rfl
    exact hp (-1) ((FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; linarith))
  have hu := h1.self_of_nhds
  have u0 : e * Real.sin (a + b * t) ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have f0 := right_ne_zero_of_mul u0
  have e0 := left_ne_zero_of_mul u0
  have l1 : HasDerivAt (fun v => a + b * v) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  have l2 : HasDerivAt (fun v => 2 * a + 2 * b * v) (2 * b) t :=
    (((hasDerivAt_id t).const_mul (2 * b)).const_add (2 * a)).congr_deriv (mul_one _)
  have d1 := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun v => e * Real.sin (a + b * v)) hu
    (l1.sin.const_mul e)
  have d2 := PowerDerivativeLaws.real.hasDerivAt_comp_div
    (f := fun v => g * Real.sin (2 * a + 2 * b * v)) (p := p + 1) (Or.inl v0) (l2.sin.const_mul g)
  refine ⟨⟨⟨h1, hV.mono fun x h => Or.inl h⟩, Or.inl ⟨⟨b0, g0⟩, m0⟩⟩, ?_⟩
  refine ((d1.fun_mul d2).mul_const _).congr_deriv ?_
  rw [PowerDerivativeLaws.real.pow_add_one p v0.ne']
  have hp' : p + 1 = -m / 2 := by linarith
  have hs : Real.sin (2 * a + 2 * b * t) = 2 * Real.sin (a + b * t) * Real.cos (a + b * t) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have hk : Real.cos (2 * a + 2 * b * t) = Real.cos (a + b * t) ^ 2 - Real.sin (a + b * t) ^ 2 := by
    rw [← Real.cos_two_mul']
    ring_nf
  have h1 := Real.sin_sq_add_cos_sq (a + b * t)
  rw [hp']
  change (_ * PowerExtension.real.pow (e * Real.sin (a + b * t)) m * _ / _ * _ + _) * _ =
    PowerExtension.real.pow (e * Real.sin (a + b * t)) m *
      PowerExtension.real.pow (g * Real.sin (2 * a + 2 * b * t)) p
  have hw := right_ne_zero_of_mul v0.ne'
  generalize PowerExtension.real.pow (e * Real.sin (a + b * t)) m = A
  generalize PowerExtension.real.pow (g * Real.sin (2 * a + 2 * b * t)) p = B
  rw [hs] at hw
  rw [hs, hk]
  have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have c0 := right_ne_zero_of_mul hw
  generalize Real.sin (a + b * t) = s at *
  generalize Real.cos (a + b * t) = k at *
  field_simp
  linear_combination A * B * h1

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #12: lowering `m` by 4 and raising `p` by 2. -/
theorem rubi04_07_04Rule012CosPowerTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule012CosPowerTimesSinPowerReduction.conditions
      rubi04_07_04Rule012CosPowerTimesSinPowerReduction.body rubi04_07_04Rule012CosPowerTimesSinPowerReduction.result
      rubi04_07_04Rule012CosPowerTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule012CosPowerTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, -, hi1, hi2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord2.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => g * I.sin (c + d * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.cos (a + b * t)) (m + (-4)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + (-4)) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W4 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule012CosPowerTimesSinPowerReduction_holds_real : rubi04_07_04Rule012CosPowerTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule012CosPowerTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi04_07_04Rule012CosPowerTimesSinPowerReduction_holds_complex : rubi04_07_04Rule012CosPowerTimesSinPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule012CosPowerTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one
    Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_07_04Rule011TwoSinPowersClosedForm`, for ℝ and ℂ. -/
theorem rubi04_07_04Rule011TwoSinPowersClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule011TwoSinPowersClosedForm.conditions rubi04_07_04Rule011TwoSinPowersClosedForm.body rubi04_07_04Rule011TwoSinPowersClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule011TwoSinPowersClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have m0 : env "m" ≠ 0 := fun h => p0 (mul_left_cancel₀ (two_ne_zero (α := 𝕜)) (by linear_combination hm - h))
  obtain ⟨-, hD⟩ := Section04_07_04.hasDerivAt_pow_mul_pow L (Section04_07_04.hasDerivAt_mul_sin L.fn (env "e") (env "a") (env "b") t)
    (Section04_07_04.hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) hF.self_of_nhds.1 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  refine ⟨_, _, (hD.mul_const (env "b" * env "g" * env "m")⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := Section04_07_04.sin_and_cos_double_angle L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)

    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD
    generalize P.pow (env "e" * I.sin (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination -A * B * ((1 - 2 * s ^ 2) * hm + 2 * env "m" * h6)
  · exact ⟨⟨hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero b0 g0) m0⟩

theorem rubi04_07_04Rule011TwoSinPowersClosedForm_holds_complex : rubi04_07_04Rule011TwoSinPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_04Rule011TwoSinPowersClosedForm_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
