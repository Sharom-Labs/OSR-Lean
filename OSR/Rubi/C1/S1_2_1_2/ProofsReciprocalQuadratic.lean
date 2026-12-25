module

public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_1_2.StatedFactoredQuadratic
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.QuotientByRoot
public import OSR.Toolkit.ReciprocalOfLinear
public import OSR.Toolkit.ReciprocalPowers
public import OSR.Toolkit.SquareRootRatio
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.1.2: the substitution of a reciprocal in a quadratic power
-/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem rule86_v2fractional_real : CRule.HoldsFX rule86.heads rule86 .real := by
  refine ⟨by simp [Supported, rule86.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [rule86] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExt.realWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hl, hp, h2p, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  rw [← h1] at hp
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    reciprocal_identity e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined (d + e * v)⁻¹ (2 * p) ∧ (PowerExt.realWith E).powDefined (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p ∧ (PowerExt.realWith E).powDefined (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨by obtain ⟨j, hj⟩ := h2p; rw [hj]; exact L.pow.int_defined _ j (inv_ne_zero hw), reciprocal_factors_defined E (inv_ne_zero hw) e0 (hQ v hw) hl hp h.2⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, reciprocal_deriv _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, y1, h.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExt.realWith E).pow (d + e * t)⁻¹ (2 * p) * (PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers L (r := -1 * M + -1 * 2 * (p + 1)) (m := M) hw y1 (by ring)
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExt.realWith E).pow (d + e * v)⁻¹ (2 * p) * (PowerExt.realWith E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p)⁻¹ = -1 * (PowerExt.realWith E).pow (d + e * t)⁻¹ (2 * p) * (PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, reciprocal_deriv _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExt.realWith E).pow (d + e * v)⁻¹ (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

theorem rule86_both_signs_v2fractional_real : CRule.HoldsFX rule86_both_signs.heads rule86_both_signs .real := by
  refine ⟨by simp [Supported, rule86_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [rule86_both_signs] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined] at hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExt.realWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    reciprocal_identity e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hC := reciprocal_power_ratio_abs E (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw] with v h hw
    exact ⟨hQ v hw, hD v, reciprocal_deriv _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, inv_ne_zero hw, h.2⟩) e0
  refine ⟨-1 * (PowerExt.realWith E).pow |(d + e * t)⁻¹| (2 * p) * (PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw] with v h ⟨u1, v1, hC⟩ hw
  have y1 : (PowerExt.realWith E).powDefined |(d + e * v)⁻¹| (2 * p) := .inl (abs_pos.2 (inv_ne_zero hw))
  obtain ⟨r1, r3⟩ := (reciprocal_powers_abs E (p := p) (m := M) hw).2
  have r4 : (PowerExt.realWith E).powDefined |(d + e * v)⁻¹| (-1 * (2 * p)) := .inl (abs_pos.2 (inv_ne_zero hw))
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExt.realWith E).pow |(d + e * v)⁻¹| (2 * p) * (PowerExt.realWith E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p)⁻¹ = -1 * (PowerExt.realWith E).pow |(d + e * t)⁻¹| (2 * p) * (PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, reciprocal_deriv _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r4, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r4, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p = Y at v2 ⊢
    generalize (PowerExt.realWith E).pow |(d + e * v)⁻¹| (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

theorem rule86_off_cut_v2fractional_complex : CRule.HoldsFX rule86_off_cut.heads rule86_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule86_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    have Q := RootCalc.complex E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals simp only [rule86_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
    all_goals try simp only [one_mul]
    · have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have hs1 := hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      refine ⟨hw.mono fun v h => ⟨hs1, mul_ne_zero (mul_ne_zero two_ne_zero l0) h⟩, ?_⟩
      have hc := hw.mono fun v h => hA v h
      exact (varies_reciprocal_factor (A := d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) e0 hw).imp (fun h => h.of_eventuallyEq hc) fun h => (h.and hc).mono fun v h => h.2 ▸ h.1
    · have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have hs1 := hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      refine ⟨hw.mono fun v h => ⟨hs1, mul_ne_zero (mul_ne_zero two_ne_zero l0) h⟩, ?_⟩
      have hc := hw.mono fun v h => hB v h
      exact (varies_reciprocal_factor (A := d + -1 * e * (b + s) * (2 * c)⁻¹) e0 hw).imp (fun h => h.of_eventuallyEq hc) fun h => (h.and hc).mono fun v h => h.2 ▸ h.1
    · have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      exact ⟨hw, .inl (varies_reciprocal_linear hc.2.1 hw)⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_triple E _ _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule86_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    reciprocal_identity e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (d + e * v)⁻¹ (2 * p) ∧ (PowerExt.complexWith E).powDefined (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p ∧ (PowerExt.complexWith E).powDefined (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨.inl h.2.2.2, ⟨.inl (hA v hw ▸ h.2.1), .inl (hB v hw ▸ h.2.2.1)⟩⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, reciprocal_deriv _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, y1, h.1.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExt.complexWith E).pow (d + e * t)⁻¹ (2 * p) * (PowerExt.complexWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers L (r := -1 * M + -1 * 2 * (p + 1)) (m := M) hw y1 (by ring)
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExt.complexWith E).pow (d + e * v)⁻¹ (2 * p) * (PowerExt.complexWith E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p)⁻¹ = -1 * (PowerExt.complexWith E).pow (d + e * t)⁻¹ (2 * p) * (PowerExt.complexWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, reciprocal_deriv _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExt.complexWith E).pow (d + e * v)⁻¹ (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

theorem listRule135_v2fractional_real : CRule.HoldsFX listRule135.heads listRule135 .real := by
  refine ⟨by simp [Supported, listRule135.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [listRule135] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExt.realWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hl, hp, h2p, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  rw [← h1] at hp
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    reciprocal_identity e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined (d + e * v)⁻¹ (2 * p) ∧ (PowerExt.realWith E).powDefined (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p ∧ (PowerExt.realWith E).powDefined (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨by obtain ⟨j, hj⟩ := h2p; rw [hj]; exact L.pow.int_defined _ j (inv_ne_zero hw), reciprocal_factors_defined E (inv_ne_zero hw) e0 (hQ v hw) hl hp h.2⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, reciprocal_deriv _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, y1, h.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExt.realWith E).pow (d + e * t)⁻¹ (2 * p) * (PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers L (r := -1 * M + -1 * 2 * (p + 1)) (m := M) hw y1 (by ring)
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExt.realWith E).pow (d + e * v)⁻¹ (2 * p) * (PowerExt.realWith E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p)⁻¹ = -1 * (PowerExt.realWith E).pow (d + e * t)⁻¹ (2 * p) * (PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, reciprocal_deriv _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExt.realWith E).pow (d + e * v)⁻¹ (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

theorem listRule135_both_signs_v2fractional_real : CRule.HoldsFX listRule135_both_signs.heads listRule135_both_signs .real := by
  refine ⟨by simp [Supported, listRule135_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [listRule135_both_signs] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined] at hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExt.realWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    reciprocal_identity e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hC := reciprocal_power_ratio_abs E (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw] with v h hw
    exact ⟨hQ v hw, hD v, reciprocal_deriv _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, inv_ne_zero hw, h.2⟩) e0
  refine ⟨-1 * (PowerExt.realWith E).pow |(d + e * t)⁻¹| (2 * p) * (PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw] with v h ⟨u1, v1, hC⟩ hw
  have y1 : (PowerExt.realWith E).powDefined |(d + e * v)⁻¹| (2 * p) := .inl (abs_pos.2 (inv_ne_zero hw))
  obtain ⟨r1, r3⟩ := (reciprocal_powers_abs E (p := p) (m := M) hw).2
  have r4 : (PowerExt.realWith E).powDefined |(d + e * v)⁻¹| (-1 * (2 * p)) := .inl (abs_pos.2 (inv_ne_zero hw))
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExt.realWith E).pow |(d + e * v)⁻¹| (2 * p) * (PowerExt.realWith E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p)⁻¹ = -1 * (PowerExt.realWith E).pow |(d + e * t)⁻¹| (2 * p) * (PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, reciprocal_deriv _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r4, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r4, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p = Y at v2 ⊢
    generalize (PowerExt.realWith E).pow |(d + e * v)⁻¹| (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

theorem listRule135_off_cut_v2fractional_complex : CRule.HoldsFX listRule135_off_cut.heads listRule135_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule135_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    have Q := RootCalc.complex E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals simp only [listRule135_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
    all_goals try simp only [one_mul]
    · have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have hs1 := hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      refine ⟨hw.mono fun v h => ⟨hs1, mul_ne_zero (mul_ne_zero two_ne_zero l0) h⟩, ?_⟩
      have hc := hw.mono fun v h => hA v h
      exact (varies_reciprocal_factor (A := d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) e0 hw).imp (fun h => h.of_eventuallyEq hc) fun h => (h.and hc).mono fun v h => h.2 ▸ h.1
    · have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have hs1 := hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      refine ⟨hw.mono fun v h => ⟨hs1, mul_ne_zero (mul_ne_zero two_ne_zero l0) h⟩, ?_⟩
      have hc := hw.mono fun v h => hB v h
      exact (varies_reciprocal_factor (A := d + -1 * e * (b + s) * (2 * c)⁻¹) e0 hw).imp (fun h => h.of_eventuallyEq hc) fun h => (h.and hc).mono fun v h => h.2 ▸ h.1
    · have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      exact ⟨hw, .inl (varies_reciprocal_linear hc.2.1 hw)⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_triple E _ _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [listRule135_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    reciprocal_identity e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (d + e * v)⁻¹ (2 * p) ∧ (PowerExt.complexWith E).powDefined (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p ∧ (PowerExt.complexWith E).powDefined (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨.inl h.2.2.2, ⟨.inl (hA v hw ▸ h.2.1), .inl (hB v hw ▸ h.2.2.1)⟩⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, reciprocal_deriv _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, reciprocal_factor_deriv _ _ _ _ hw, y1, h.1.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExt.complexWith E).pow (d + e * t)⁻¹ (2 * p) * (PowerExt.complexWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers L (r := -1 * M + -1 * 2 * (p + 1)) (m := M) hw y1 (by ring)
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExt.complexWith E).pow (d + e * v)⁻¹ (2 * p) * (PowerExt.complexWith E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p)⁻¹ = -1 * (PowerExt.complexWith E).pow (d + e * t)⁻¹ (2 * p) * (PowerExt.complexWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, reciprocal_deriv _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.complexWith E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExt.complexWith E).pow (d + e * v)⁻¹ (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

end OSR.Rubi.S1_2_1_2
