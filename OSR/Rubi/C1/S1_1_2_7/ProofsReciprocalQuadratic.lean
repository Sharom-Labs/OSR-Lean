module

public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_1_2_7.StatedFactoredQuadratic
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.QuotientByRoot
public import OSR.Toolkit.ReciprocalOfLinear
public import OSR.Toolkit.ReciprocalPowers
public import OSR.Toolkit.SquareRootRatio
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.2.7: the substitution of a reciprocal in a quadratic power
-/

namespace OSR.Rubi.S1_1_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real := by
  refine ⟨by simp [Supported, rule57.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [rule57] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExt.realWith E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨⟨M, rfl⟩, e0, hl, hp, h2p, hs⟩ := hc
  have l0 : b ≠ 0 := by
    rintro rfl
    rcases hs.1 with ⟨n, h1, h2⟩ | h
    · rw [FractionalPower.toInt?_neg_one] at h1
      obtain rfl := Option.some.inj h1
      exact h2 (by norm_num) rfl
    · exact L.pow.ne_zero _ _ h rfl
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
  replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
  have h1 : b * ((c + -1 * d * s) * (c + d * s)) = b * c ^ 2 + a * d ^ 2 := by field_simp; linear_combination (-d ^ 2) * sq
  rw [← h1] at hp
  have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (c + d * v) ≠ 0 → (a + b * v ^ 2) * (c + d * v)⁻¹ ^ 2 = b * (d ^ 2)⁻¹ * ((1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) * (1 + -1 * (c + d * s) * (c + d * v)⁻¹)) := fun v h =>
    reciprocal_identity e0 h (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : b * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v ^ 2) (b * (2 * v)) v := fun v =>
    (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined (c + d * v)⁻¹ (2 * p) ∧ (PowerExt.realWith E).powDefined (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p ∧ (PowerExt.realWith E).powDefined (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨by obtain ⟨j, hj⟩ := h2p; rw [hj]; exact L.pow.int_defined _ j (inv_ne_zero hw), reciprocal_factors_defined E (inv_ne_zero hw) e0 (hQ v hw) hl hp h.2⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, reciprocal_deriv _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, y1, h.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExt.realWith E).pow (a + b * t ^ 2) p * (PowerExt.realWith E).pow (c + d * t)⁻¹ (2 * p) * (d * (PowerExt.realWith E).pow (1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (c + d * s) * (c + d * t)⁻¹) p)⁻¹, fun v => -d * (c + d * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers_inv L (r := M + 2 * p + 2) (m := M) hw y1 (by ring)
  have r2 := L.alg.ne_zero _ _ r1
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExt.realWith E).pow (a + b * v ^ 2) p * (PowerExt.realWith E).pow (c + d * v)⁻¹ (2 * p) * (d * (PowerExt.realWith E).pow (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p)⁻¹ = -1 * (PowerExt.realWith E).pow (a + b * t ^ 2) p * (PowerExt.realWith E).pow (c + d * t)⁻¹ (2 * p) * (d * (PowerExt.realWith E).pow (1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (c + d * s) * (c + d * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hw, reciprocal_deriv _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExt.realWith E).pow (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExt.realWith E).pow (c + d * v)⁻¹ (2 * p) = Z at y2 r2 ⊢
    generalize (c + d * v)⁻¹ = y at r2 ⊢
    field_simp

theorem rule57_both_signs_v2fractional_real : CRule.HoldsFX rule57_both_signs.heads rule57_both_signs .real := by
  refine ⟨by simp [Supported, rule57_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [rule57_both_signs] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined] at hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExt.realWith E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨⟨M, rfl⟩, e0, hs⟩ := hc
  have l0 : b ≠ 0 := by
    rintro rfl
    rcases hs.1 with ⟨n, h1, h2⟩ | h
    · rw [FractionalPower.toInt?_neg_one] at h1
      obtain rfl := Option.some.inj h1
      exact h2 (by norm_num) rfl
    · exact L.pow.ne_zero _ _ h rfl
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
  replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
  have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (c + d * v) ≠ 0 → (a + b * v ^ 2) * (c + d * v)⁻¹ ^ 2 = b * (d ^ 2)⁻¹ * ((1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) * (1 + -1 * (c + d * s) * (c + d * v)⁻¹)) := fun v h =>
    reciprocal_identity e0 h (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : b * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v ^ 2) (b * (2 * v)) v := fun v =>
    (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
  have hC := reciprocal_power_ratio_abs E (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw] with v h hw
    exact ⟨hQ v hw, hD v, reciprocal_deriv _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, inv_ne_zero hw, h.2⟩) e0
  refine ⟨-1 * (PowerExt.realWith E).pow (a + b * t ^ 2) p * (PowerExt.realWith E).pow |(c + d * t)⁻¹| (2 * p) * (d * (PowerExt.realWith E).pow |1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (c + d * s) * (c + d * t)⁻¹| p)⁻¹, fun v => -d * (c + d * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw] with v h ⟨u1, v1, hC⟩ hw
  have y1 : (PowerExt.realWith E).powDefined |(c + d * v)⁻¹| (2 * p) := .inl (abs_pos.2 (inv_ne_zero hw))
  obtain ⟨r1, r2, r3⟩ := (reciprocal_powers_abs E (p := p) (m := M) hw).1
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExt.realWith E).pow (a + b * v ^ 2) p * (PowerExt.realWith E).pow |(c + d * v)⁻¹| (2 * p) * (d * (PowerExt.realWith E).pow |1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (c + d * s) * (c + d * v)⁻¹| p)⁻¹ = -1 * (PowerExt.realWith E).pow (a + b * t ^ 2) p * (PowerExt.realWith E).pow |(c + d * t)⁻¹| (2 * p) * (d * (PowerExt.realWith E).pow |1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (c + d * s) * (c + d * t)⁻¹| p)⁻¹ := by linear_combination -hC
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hw, reciprocal_deriv _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExt.realWith E).pow |1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹| p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow |1 + -1 * (c + d * s) * (c + d * v)⁻¹| p = Y at v2 ⊢
    generalize (PowerExt.realWith E).pow |(c + d * v)⁻¹| (2 * p) = Z at y2 r2 ⊢
    generalize (c + d * v)⁻¹ = y at r2 ⊢
    field_simp

theorem rule57_off_cut_v2fractional_complex : CRule.HoldsFX rule57_off_cut.heads rule57_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule57_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    have Q := RootCalc.complex E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals simp only [rule57_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
    all_goals try simp only [one_mul]
    · have pn : (PowerExt.complexWith E).pow b (-1) = b⁻¹ := by
        simpa using L.pow.pow_int b (-1)
      obtain ⟨⟨M, rfl⟩, e0, hs⟩ := hc
      have l0 : b ≠ 0 := by
        rintro rfl
        rcases hs.1 with ⟨n, h1, h2⟩ | h
        · rw [FractionalPower.toInt?_neg_one] at h1
          obtain rfl := Option.some.inj h1
          exact h2 (by norm_num) rfl
        · exact L.pow.ne_zero _ _ h rfl
      replace hs := hs.2
      rw [pn] at hs
      have hs1 := hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
      replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
      have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      exact ⟨hw.mono fun v h => ⟨⟨l0, hs1⟩, h⟩, varies_reciprocal_factor e0 hw⟩
    · have pn : (PowerExt.complexWith E).pow b (-1) = b⁻¹ := by
        simpa using L.pow.pow_int b (-1)
      obtain ⟨⟨M, rfl⟩, e0, hs⟩ := hc
      have l0 : b ≠ 0 := by
        rintro rfl
        rcases hs.1 with ⟨n, h1, h2⟩ | h
        · rw [FractionalPower.toInt?_neg_one] at h1
          obtain rfl := Option.some.inj h1
          exact h2 (by norm_num) rfl
        · exact L.pow.ne_zero _ _ h rfl
      replace hs := hs.2
      rw [pn] at hs
      have hs1 := hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
      replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
      have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      exact ⟨hw.mono fun v h => ⟨⟨l0, hs1⟩, h⟩, varies_reciprocal_factor e0 hw⟩
    · have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      exact ⟨hw, .inl (varies_reciprocal_linear hc.2.1 hw)⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_triple E _ _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule57_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExt.complexWith E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨⟨M, rfl⟩, e0, hs⟩ := hc
  have l0 : b ≠ 0 := by
    rintro rfl
    rcases hs.1 with ⟨n, h1, h2⟩ | h
    · rw [FractionalPower.toInt?_neg_one] at h1
      obtain rfl := Option.some.inj h1
      exact h2 (by norm_num) rfl
    · exact L.pow.ne_zero _ _ h rfl
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.complex.withExt E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
  replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
  have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1.1
  have hQ : ∀ v, (c + d * v) ≠ 0 → (a + b * v ^ 2) * (c + d * v)⁻¹ ^ 2 = b * (d ^ 2)⁻¹ * ((1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) * (1 + -1 * (c + d * s) * (c + d * v)⁻¹)) := fun v h =>
    reciprocal_identity e0 h (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : b * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v ^ 2) (b * (2 * v)) v := fun v =>
    (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (c + d * v)⁻¹ (2 * p) ∧ (PowerExt.complexWith E).powDefined (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p ∧ (PowerExt.complexWith E).powDefined (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨.inl h.2.2.2, ⟨.inl h.2.1, .inl h.2.2.1⟩⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, reciprocal_deriv _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, y1, h.1.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExt.complexWith E).pow (a + b * t ^ 2) p * (PowerExt.complexWith E).pow (c + d * t)⁻¹ (2 * p) * (d * (PowerExt.complexWith E).pow (1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (c + d * s) * (c + d * t)⁻¹) p)⁻¹, fun v => -d * (c + d * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers_inv L (r := M + 2 * p + 2) (m := M) hw y1 (by ring)
  have r2 := L.alg.ne_zero _ _ r1
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExt.complexWith E).pow (a + b * v ^ 2) p * (PowerExt.complexWith E).pow (c + d * v)⁻¹ (2 * p) * (d * (PowerExt.complexWith E).pow (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p)⁻¹ = -1 * (PowerExt.complexWith E).pow (a + b * t ^ 2) p * (PowerExt.complexWith E).pow (c + d * t)⁻¹ (2 * p) * (d * (PowerExt.complexWith E).pow (1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (c + d * s) * (c + d * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hw, reciprocal_deriv _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExt.complexWith E).pow (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.complexWith E).pow (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExt.complexWith E).pow (c + d * v)⁻¹ (2 * p) = Z at y2 r2 ⊢
    generalize (c + d * v)⁻¹ = y at r2 ⊢
    field_simp

end OSR.Rubi.S1_1_2_7
