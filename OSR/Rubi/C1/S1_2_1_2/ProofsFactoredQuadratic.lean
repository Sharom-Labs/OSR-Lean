module

public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_1_2.StatedFactoredQuadratic
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.FactoredSubstitution
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.QuotientByRoot
public import OSR.Toolkit.ReciprocalPowers
public import OSR.Toolkit.SquareRootRatio
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.1.2: a quadratic power split into two linear factors
-/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem rule87_v2fractional_real : CRule.HoldsFX rule87.heads rule87 .real := by
  refine ⟨by simp [Supported, rule87.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [rule87] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  have pn : (PowerExt.realWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hl, hp, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p ∧ (PowerExt.realWith E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact factors_defined E e0 h1 (hQ v) hl hp h.2
  have hC := product_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.2, u1, v1⟩) e
  refine ⟨(PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.realWith E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

theorem rule87_both_signs_v2fractional_real : CRule.HoldsFX rule87_both_signs.heads rule87_both_signs .real := by
  refine ⟨by simp [Supported, rule87_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [rule87_both_signs] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined] at hF ⊢
  have pn : (PowerExt.realWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hC := product_ratio_abs E (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF] with v h
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.2⟩) e
  refine ⟨(PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow |1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹| p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hC] with v h ⟨u1, v1, hC⟩
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.realWith E).pow |1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹| p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow |1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹| p = Y at v2 ⊢
    field_simp

theorem rule87_off_cut_v2fractional_complex : CRule.HoldsFX rule87_off_cut.heads rule87_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule87_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    have Q := RootCalc.complex E
    refine cutThin_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rule87_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
    · have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨hN, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, mul_ne_zero two_ne_zero l0⟩, A0⟩, varies_factor e0 A0⟩
    · have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨hN, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, mul_ne_zero two_ne_zero l0⟩, B0⟩, varies_factor e0 B0⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule87_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p ∧ (PowerExt.complexWith E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact ⟨.inl h.2.1, .inl h.2.2⟩
  have hC := product_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.1.2, u1, v1⟩) e
  refine ⟨(PowerExt.complexWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.complexWith E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h.1, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h.1, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.complexWith E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.complexWith E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

theorem listRule136_v2fractional_real : CRule.HoldsFX listRule136.heads listRule136 .real := by
  refine ⟨by simp [Supported, listRule136.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [listRule136] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  have pn : (PowerExt.realWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hl, hp, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p ∧ (PowerExt.realWith E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact factors_defined E e0 h1 (hQ v) hl hp h.2
  have hC := product_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.2, u1, v1⟩) e
  refine ⟨(PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.realWith E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

theorem listRule136_both_signs_v2fractional_real : CRule.HoldsFX listRule136_both_signs.heads listRule136_both_signs .real := by
  refine ⟨by simp [Supported, listRule136_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [listRule136_both_signs] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined] at hF ⊢
  have pn : (PowerExt.realWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hC := product_ratio_abs E (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF] with v h
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.2⟩) e
  refine ⟨(PowerExt.realWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.realWith E).pow |1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹| p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hC] with v h ⟨u1, v1, hC⟩
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.realWith E).pow |1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹| p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow |1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹| p = Y at v2 ⊢
    field_simp

theorem listRule136_off_cut_v2fractional_complex : CRule.HoldsFX listRule136_off_cut.heads listRule136_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule136_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    have Q := RootCalc.complex E
    refine cutThin_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [listRule136_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
    · have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨hN, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, mul_ne_zero two_ne_zero l0⟩, A0⟩, varies_factor e0 A0⟩
    · have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨hN, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, mul_ne_zero two_ne_zero l0⟩, B0⟩, varies_factor e0 B0⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [listRule136_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  have pn : (PowerExt.complexWith E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p ∧ (PowerExt.complexWith E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact ⟨.inl h.2.1, .inl h.2.2⟩
  have hC := product_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.1.2, u1, v1⟩) e
  refine ⟨(PowerExt.complexWith E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExt.complexWith E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h.1, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h.1, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.complexWith E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.complexWith E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

theorem listRule137_v2fractional_real : CRule.HoldsFX listRule137.heads listRule137 .real := by
  refine ⟨by simp [Supported, listRule137.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [listRule137] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨hN, e0, l0, hl, hp, hs⟩ := hc
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (-1 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + e * s * c⁻¹) * (d + -1 * e * s * c⁻¹)) = c * d ^ 2 + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + c * v ^ 2 = (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined (1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) p ∧ (PowerExt.realWith E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact factors_defined E e0 h1 (hQ v) hl hp h.2
  have hC := product_ratio L (Q := fun v => a + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.2, u1, v1⟩) e
  refine ⟨(PowerExt.realWith E).pow (a + c * t ^ 2) p * (e * (PowerExt.realWith E).pow (1 + -1 * (d + e * t) * (d + e * s * c⁻¹)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (d + e * t) * (d + -1 * e * s * c⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.realWith E).pow (1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

theorem listRule137_both_signs_v2fractional_real : CRule.HoldsFX listRule137_both_signs.heads listRule137_both_signs .real := by
  refine ⟨by simp [Supported, listRule137_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [listRule137_both_signs] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined] at hF ⊢
  obtain ⟨hN, e0, l0, hs⟩ := hc
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.real.withExt E).root (-1 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + e * s * c⁻¹) * (d + -1 * e * s * c⁻¹)) = c * d ^ 2 + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + c * v ^ 2 = (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hC := product_ratio_abs E (Q := fun v => a + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF] with v h
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.2⟩) e
  refine ⟨(PowerExt.realWith E).pow (a + c * t ^ 2) p * (e * (PowerExt.realWith E).pow |1 + -1 * (d + e * t) * (d + e * s * c⁻¹)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (d + e * t) * (d + -1 * e * s * c⁻¹)⁻¹| p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hC] with v h ⟨u1, v1, hC⟩
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.realWith E).pow |1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹| p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow |1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹| p = Y at v2 ⊢
    field_simp

theorem listRule137_off_cut_v2fractional_complex : CRule.HoldsFX listRule137_off_cut.heads listRule137_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule137_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    have Q := RootCalc.complex E
    refine cutThin_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [listRule137_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
    · obtain ⟨hN, e0, l0, hs⟩ := hc
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (-1 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + e * s * c⁻¹) * (d + -1 * e * s * c⁻¹)) = c * d ^ 2 + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, l0⟩, A0⟩, varies_factor e0 A0⟩
    · obtain ⟨hN, e0, l0, hs⟩ := hc
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (-1 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + e * s * c⁻¹) * (d + -1 * e * s * c⁻¹)) = c * d ^ 2 + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, l0⟩, B0⟩, varies_factor e0 B0⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [listRule137_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨hN, e0, l0, hs⟩ := hc
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (Interp.complex.withExt E).root (-1 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + e * s * c⁻¹) * (d + -1 * e * s * c⁻¹)) = c * d ^ 2 + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + c * v ^ 2 = (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) p ∧ (PowerExt.complexWith E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact ⟨.inl h.2.1, .inl h.2.2⟩
  have hC := product_ratio L (Q := fun v => a + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.1.2, u1, v1⟩) e
  refine ⟨(PowerExt.complexWith E).pow (a + c * t ^ 2) p * (e * (PowerExt.complexWith E).pow (1 + -1 * (d + e * t) * (d + e * s * c⁻¹)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (d + e * t) * (d + -1 * e * s * c⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h.1, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h.1, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.complexWith E).pow (1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.complexWith E).pow (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

end OSR.Rubi.S1_2_1_2
