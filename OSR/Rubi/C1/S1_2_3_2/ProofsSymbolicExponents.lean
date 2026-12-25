module

public import OSR.Rubi.C1.S1_2_3_2.Stated2
public import OSR.Rubi.C1.S1_2_3_2.Stated3
public import OSR.Rubi.C1.S1_2_3_2.Stated4
public import OSR.Rubi.C1.S1_2_3_2.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.ReciprocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.2.3.2: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_2_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule40.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule40] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "b" = b, env "v0" = v0, env "v1" = v1, env "n" = n, env "c" = c, env "p" = p, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, h1, h2⟩ := hc
  have hu : ∀ v, u0 + u1 * v = u1 * v1⁻¹ * (v0 + v1 * v) := fun v => by field_simp; linear_combination h1
  have c0 : u1 * v1⁻¹ ≠ 0 := fun h0 => (Laws.complexWith E).pow.ne_zero _ _ (show (PowerExt.complexWith E).powDefined (u0 + u1 * t) m by
    have := hF.self_of_nhds; simp only [this]) (by rw [hu, h0, zero_mul])
  obtain ⟨ω, hω⟩ := ratio_near_complex E (m := m) (u := fun v => u0 + u1 * v) (v := fun v => v0 + v1 * v) (x := t) (by fun_prop) c0
    (hF.mono fun v hv => ⟨hu v, by simp only [hv], hv.2⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨w0, w1, w2⟩
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  rw [w2]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, and_self, or_true], by field_simp⟩

theorem rule40_corrected_v2fractional_real : CRule.HoldsFX rule40_corrected.heads rule40_corrected .real := by
  refine ⟨by simp [Supported, rule40_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule40, rule40_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and] at hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "b" = b, env "v0" = v0, env "v1" = v1, env "n" = n, env "c" = c, env "p" = p, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, h1, h2⟩ := hc
  have hu : ∀ v, u0 + u1 * v = u1 * v1⁻¹ * (v0 + v1 * v) := fun v => by field_simp; linear_combination h1
  obtain ⟨ω, hω⟩ := ratio_near_real E (m := m) (u := fun v => u0 + u1 * v) (v := fun v => v0 + v1 * v) (x := t) (by fun_prop)
    (hF.mono fun v hv => ⟨hu v, by simp only [hv]⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨w0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  rw [w2]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, and_self, or_true], by field_simp⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule29.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule29] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul] at hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  generalize (Interp.complex.withExt E).ext.fn "k" [m] = k at hc ⊢
  obtain ⟨⟨kd, j, rfl⟩, rfl⟩ := hc
  obtain ⟨ω, hω⟩ := ratio_recip_complex E (e := d) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.complexWith E).powDefined (d * v) m := by simp only [hv]
  have e0 : d ≠ 0 := left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (Laws.complexWith E).pow_add_two w1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  obtain ⟨d1, f1⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := 2 * n) (q := -2 * n) (by simp only [hv]) (by ring)
  obtain ⟨⟨g1, g2⟩, g3⟩ := (Laws.complexWith E).whole_part_recip j e0 v0 hu w1
  rw [w2, inv_mul_cancel_right₀ w3] at g3
  have g4 := (Laws.complexWith E).pow.int_defined d j e0
  rw [(Laws.complexWith E).pow.pow_int]
  rw [w2, w5]
  generalize (PowerExt.complexWith E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [kd, g1, g2, g4, v0, not_false_eq_true, or_true, and_self], by linear_combination (-1) * g3⟩, ?_, ?_⟩
  · simp only [hv, d0, d1, f0, f1, w4, w6, not_false_eq_true, and_self, or_true]
  · simp only [f0, f1]
    field_simp

theorem rule29_corrected_v2fractional_real : CRule.HoldsFX rule29_corrected.heads rule29_corrected .real := by
  refine ⟨by simp [Supported, rule29_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule29, rule29_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, withExt_abs, withExt_abs_defined, true_and, and_true] at hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain rfl := hc
  obtain ⟨ω, hω⟩ := ratio_recip_real E (e := d) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => by simp only [hv])
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.realWith E).powDefined (d * v) m := by simp only [hv]
  have e0 : d ≠ 0 := left_ne_zero_of_mul ((Laws.realWith E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (Laws.realWith E).pow_add_two w1
  rw [sq_abs] at w5
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.realWith E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  obtain ⟨d1, f1⟩ := PowerIdentities.pow_recip_neg (.realWith E) (x := v) (n := 2 * n) (q := -2 * n) (by simp only [hv]) (by ring)
  rw [w2, w5]
  generalize (PowerExt.realWith E).pow |v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, d1, f0, f1, w4, w6, not_false_eq_true, and_self, or_true]
  · simp only [f0, f1]
    field_simp

theorem rule10_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (G : I.ext.Gives ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals rule10.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule10] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, hn, hm, h0⟩ := hc
  obtain ⟨k, i, l, k0, g1, g2, hi1, hl⟩ := gcd_read G hm hn h0
  simp only [g1, g2, L.pow.pow_int]
  refine ⟨(k : 𝕜)⁻¹, fun v => k * (v ^ k * v⁻¹), ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ (show P.powDefined v m by simp only [hv])
  have y0 := zpow_ne_zero k v0
  obtain ⟨w1, w2⟩ := L.pow_carry_int k0 v0 hi1
  obtain ⟨a1, a2⟩ := L.pow_of_int_pow k0 v0 hl
  obtain ⟨b1, b2⟩ := L.pow_of_int_pow (e := 2 * n) (i := 2 * l) k0 v0 (by rw [hl]; push_cast; ring)
  refine ⟨⟨by simp only [and_self, L.pow.int_defined _ _ v0], hasStrictDerivAt_zpow_near v0 k, mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero v0))⟩, ?_, ?_, ?_⟩
  · simp only [k0, one_mul, not_false_eq_true, and_self]
  · simp only [hv, k0, w1, a1, b1, a2, b2, not_false_eq_true, or_true, and_self]
  · rw [w2]
    simp only [a2, b2]
    field_simp

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.greatestCommonDivisor], fun E hE => rule10_subst (Laws.realWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule10.heads]) _ rfl)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.greatestCommonDivisor], fun E hE => rule10_subst (Laws.complexWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule10.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_3_2
