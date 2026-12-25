module

public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_1_2_7.StatedFactoredQuadratic
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.FactoredSubstitution
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.QuotientByRoot
public import OSR.Toolkit.ReciprocalPowers
public import OSR.Toolkit.SquareRootRatio
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.2.7: a quadratic power split into two linear factors
-/

namespace OSR.Rubi.S1_1_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem rule66_v2fractional_real : CRule.HoldsFX rule66.heads rule66 .real := by
  refine ⟨by simp [Supported, rule66.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [rule66] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  have pn : (PowerExt.realWith E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨hN, e0, hl, hp, hs⟩ := hc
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
  have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v ^ 2 = (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ * ((1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) * (1 + -1 * (c + d * v) * (c + d * s)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined (1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) p ∧ (PowerExt.realWith E).powDefined (1 + -1 * (c + d * v) * (c + d * s)⁻¹) p := by
    filter_upwards [hF] with v h
    exact factors_defined E e0 h1 (hQ v) hl hp h.2
  have hC := product_ratio L (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.2, u1, v1⟩) d
  refine ⟨(PowerExt.realWith E).pow (a + b * t ^ 2) p * (d * (PowerExt.realWith E).pow (1 + -1 * (c + d * t) * (c + -1 * d * s)⁻¹) p * (PowerExt.realWith E).pow (1 + -1 * (c + d * t) * (c + d * s)⁻¹) p)⁻¹, fun _ => d, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => c + d * w) d v := (((hasStrictDerivAt_id v).const_mul d).const_add c).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.realWith E).pow (1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow (1 + -1 * (c + d * v) * (c + d * s)⁻¹) p = Y at v2 ⊢
    field_simp

theorem rule66_both_signs_v2fractional_real : CRule.HoldsFX rule66_both_signs.heads rule66_both_signs .real := by
  refine ⟨by simp [Supported, rule66_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  have Q := RootCalc.real E
  simp only [rule66_both_signs] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined] at hF ⊢
  have pn : (PowerExt.realWith E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨hN, e0, hs⟩ := hc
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
  have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v ^ 2 = (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ * ((1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) * (1 + -1 * (c + d * v) * (c + d * s)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hC := product_ratio_abs E (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF] with v h
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.2⟩) d
  refine ⟨(PowerExt.realWith E).pow (a + b * t ^ 2) p * (d * (PowerExt.realWith E).pow |1 + -1 * (c + d * t) * (c + -1 * d * s)⁻¹| p * (PowerExt.realWith E).pow |1 + -1 * (c + d * t) * (c + d * s)⁻¹| p)⁻¹, fun _ => d, ?_⟩
  filter_upwards [hF, hC] with v h ⟨u1, v1, hC⟩
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => c + d * w) d v := (((hasStrictDerivAt_id v).const_mul d).const_add c).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.realWith E).pow |1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹| p = X at u2 ⊢
    generalize (PowerExt.realWith E).pow |1 + -1 * (c + d * v) * (c + d * s)⁻¹| p = Y at v2 ⊢
    field_simp

theorem rule66_off_cut_v2fractional_complex : CRule.HoldsFX rule66_off_cut.heads rule66_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule66_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    have Q := RootCalc.complex E
    refine cutThin_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rule66_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
    · have pn : (PowerExt.complexWith E).pow b (-1) = b⁻¹ := by
        simpa using L.pow.pow_int b (-1)
      obtain ⟨hN, e0, hs⟩ := hc
      have l0 : b ≠ 0 := by
        rintro rfl
        rcases hs.1 with ⟨n, h1, h2⟩ | h
        · rw [FractionalPower.toInt?_neg_one] at h1
          obtain rfl := Option.some.inj h1
          exact h2 (by norm_num) rfl
        · exact L.pow.ne_zero _ _ h rfl
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
      replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
      have h1 : b * ((c + -1 * d * s) * (c + d * s)) = b * c ^ 2 + a * d ^ 2 := by field_simp; linear_combination (-d ^ 2) * sq
      have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨l0, hs⟩, A0⟩, varies_factor e0 A0⟩
    · have pn : (PowerExt.complexWith E).pow b (-1) = b⁻¹ := by
        simpa using L.pow.pow_int b (-1)
      obtain ⟨hN, e0, hs⟩ := hc
      have l0 : b ≠ 0 := by
        rintro rfl
        rcases hs.1 with ⟨n, h1, h2⟩ | h
        · rw [FractionalPower.toInt?_neg_one] at h1
          obtain rfl := Option.some.inj h1
          exact h2 (by norm_num) rfl
        · exact L.pow.ne_zero _ _ h rfl
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (Interp.complex.withExt E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
      replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
      have h1 : b * ((c + -1 * d * s) * (c + d * s)) = b * c ^ 2 + a * d ^ 2 := by field_simp; linear_combination (-d ^ 2) * sq
      have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨l0, hs⟩, B0⟩, varies_factor e0 B0⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule66_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  have pn : (PowerExt.complexWith E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨hN, e0, hs⟩ := hc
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
  have h1 : b * ((c + -1 * d * s) * (c + d * s)) = b * c ^ 2 + a * d ^ 2 := by field_simp; linear_combination (-d ^ 2) * sq
  have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v ^ 2 = (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ * ((1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) * (1 + -1 * (c + d * v) * (c + d * s)⁻¹)) := fun v =>
    factor_identity A0 B0 e0 h1 (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) p ∧ (PowerExt.complexWith E).powDefined (1 + -1 * (c + d * v) * (c + d * s)⁻¹) p := by
    filter_upwards [hF] with v h
    exact ⟨.inl h.2.1, .inl h.2.2⟩
  have hC := product_ratio L (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, factor_deriv _ _ _ v, factor_deriv _ _ _ v, h.1.2, u1, v1⟩) d
  refine ⟨(PowerExt.complexWith E).pow (a + b * t ^ 2) p * (d * (PowerExt.complexWith E).pow (1 + -1 * (c + d * t) * (c + -1 * d * s)⁻¹) p * (PowerExt.complexWith E).pow (1 + -1 * (c + d * t) * (c + d * s)⁻¹) p)⁻¹, fun _ => d, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => c + d * w) d v := (((hasStrictDerivAt_id v).const_mul d).const_add c).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1.1
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h.1, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h.1, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExt.complexWith E).pow (1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) p = X at u2 ⊢
    generalize (PowerExt.complexWith E).pow (1 + -1 * (c + d * v) * (c + d * s)⁻¹) p = Y at v2 ⊢
    field_simp

end OSR.Rubi.S1_1_2_7
