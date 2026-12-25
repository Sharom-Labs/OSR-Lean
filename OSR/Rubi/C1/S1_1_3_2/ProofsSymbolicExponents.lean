module

public import OSR.Rubi.C1.S1_1_3_2.Stated2
public import OSR.Rubi.C1.S1_1_3_2.Stated3
public import OSR.Rubi.C1.S1_1_3_2.Stated5
public import OSR.Rubi.C1.S1_1_3_2.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.ReciprocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.1.3.2: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule112_v2fractional_complex : CRule.HoldsFX rule112.heads rule112 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule112.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule112] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "b" = b, env "v0" = v0, env "v1" = v1, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2⟩ := hc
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
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, and_self], by field_simp⟩

theorem rule112_corrected_v2fractional_real : CRule.HoldsFX rule112_corrected.heads rule112_corrected .real := by
  refine ⟨by simp [Supported, rule112_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule112, rule112_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and] at hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "b" = b, env "v0" = v0, env "v1" = v1, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2⟩ := hc
  have hu : ∀ v, u0 + u1 * v = u1 * v1⁻¹ * (v0 + v1 * v) := fun v => by field_simp; linear_combination h1
  obtain ⟨ω, hω⟩ := ratio_near_real E (m := m) (u := fun v => u0 + u1 * v) (v := fun v => v0 + v1 * v) (x := t) (by fun_prop)
    (hF.mono fun v hv => ⟨hu v, by simp only [hv]⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨w0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  rw [w2]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, and_self], by field_simp⟩

theorem rule77_v2fractional_complex : CRule.HoldsFX rule77.heads rule77 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule77.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule77] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul] at hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨ω, hω⟩ := ratio_recip_complex E (e := c) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.complexWith E).powDefined (c * v) m := by simp only [hv]
  have e0 : c ≠ 0 := left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (Laws.complexWith E).pow_add_two w1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  have g1 := (Laws.complexWith E).shift (e := m + 1) 1 1 hu rfl (by push_cast; ring) rfl
  have g2 := (Laws.complexWith E).shift (e := m + 1) 1 1 w1 rfl (by push_cast; ring) rfl
  simp only [zpow_one] at g1 g2
  rw [g1.2, g2.2]
  rw [w2, w5]
  generalize (PowerExt.complexWith E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨⟨e0, g1.1⟩, v0, g2.1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rule77_corrected_v2fractional_real : CRule.HoldsFX rule77_corrected.heads rule77_corrected .real := by
  refine ⟨by simp [Supported, rule77_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule77, rule77_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, withExt_abs, withExt_abs_defined, true_and, and_true] at hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨ω, hω⟩ := ratio_recip_real E (e := c) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => by simp only [hv])
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.realWith E).powDefined (c * v) m := by simp only [hv]
  have e0 : c ≠ 0 := left_ne_zero_of_mul ((Laws.realWith E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (Laws.realWith E).pow_add_two w1
  rw [sq_abs] at w5
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.realWith E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  rw [w2, w5]
  generalize (PowerExt.realWith E).pow |v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rule78_v2fractional_complex : CRule.HoldsFX rule78.heads rule78 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule78.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule78] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul] at hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2, env "b2" = b2 at hc hF ⊢
  obtain ⟨ω, hω⟩ := ratio_recip_complex E (e := c) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.complexWith E).powDefined (c * v) m := by simp only [hv]
  have e0 : c ≠ 0 := left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (Laws.complexWith E).pow_add_two w1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  have g1 := (Laws.complexWith E).shift (e := m + 1) 1 1 hu rfl (by push_cast; ring) rfl
  have g2 := (Laws.complexWith E).shift (e := m + 1) 1 1 w1 rfl (by push_cast; ring) rfl
  simp only [zpow_one] at g1 g2
  rw [g1.2, g2.2]
  rw [w2, w5]
  generalize (PowerExt.complexWith E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨⟨e0, g1.1⟩, v0, g2.1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rule78_corrected_v2fractional_real : CRule.HoldsFX rule78_corrected.heads rule78_corrected .real := by
  refine ⟨by simp [Supported, rule78_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule78, rule78_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, withExt_abs, withExt_abs_defined, true_and, and_true] at hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2, env "b2" = b2 at hc hF ⊢
  obtain ⟨ω, hω⟩ := ratio_recip_real E (e := c) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => by simp only [hv])
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.realWith E).powDefined (c * v) m := by simp only [hv]
  have e0 : c ≠ 0 := left_ne_zero_of_mul ((Laws.realWith E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (Laws.realWith E).pow_add_two w1
  rw [sq_abs] at w5
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.realWith E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  rw [w2, w5]
  generalize (PowerExt.realWith E).pow |v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rule17_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (G : I.ext.Gives ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    AntiderivSubstHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals rule17.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule17] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hn, hm, h0⟩ := hc
  obtain ⟨k, i, l, k0, g1, g2, hi1, hl⟩ := gcd_read G hm hn h0
  simp only [g1, g2, L.pow.pow_int]
  refine ⟨(k : 𝕜)⁻¹, fun v => k * (v ^ k * v⁻¹), ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ (show P.powDefined v m by simp only [hv])
  have y0 := zpow_ne_zero k v0
  obtain ⟨w1, w2⟩ := L.pow_carry_int k0 v0 hi1
  obtain ⟨a1, a2⟩ := L.pow_of_int_pow k0 v0 hl
  refine ⟨⟨by simp only [and_self, L.pow.int_defined _ _ v0], hasStrictDerivAt_zpow_near v0 k, mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero v0))⟩, ?_, ?_, ?_⟩
  · simp only [k0, one_mul, not_false_eq_true, and_self]
  · simp only [hv, k0, w1, a1, a2, not_false_eq_true, or_true, and_self]
  · rw [w2]
    simp only [a2]
    field_simp

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads, Heads.greatestCommonDivisor], fun E hE => rule17_subst (Laws.realWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule17.heads]) _ rfl)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads, Heads.greatestCommonDivisor], fun E hE => rule17_subst (Laws.complexWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule17.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_3_2
