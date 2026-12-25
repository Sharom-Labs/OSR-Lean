module

public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Rubi.C1.S1_2_3_4.Stated2
public import OSR.Rubi.C1.S1_2_3_4.Stated3
public import OSR.Rubi.C1.S1_2_3_4.Stated4
public import OSR.Rubi.C1.S1_2_3_4.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.ReciprocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.2.3.4: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_2_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule98_v2fractional_complex : CRule.HoldsFX rule98.heads rule98 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule98.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule98] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "d" = d, env "e" = e, env "v0" = v0, env "v1" = v1, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hF ⊢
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

theorem rule98_corrected_v2fractional_real : CRule.HoldsFX rule98_corrected.heads rule98_corrected .real := by
  refine ⟨by simp [Supported, rule98_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule98, rule98_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and] at hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "d" = d, env "e" = e, env "v0" = v0, env "v1" = v1, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hF ⊢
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

theorem rule79_v2fractional_complex : CRule.HoldsFX rule79.heads rule79 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule79.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule79] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  generalize (Interp.complex.withExt E).ext.fn "k" [m] = k at hc ⊢
  obtain ⟨⟨kd, j, rfl⟩, rfl⟩ := hc
  obtain ⟨ω, hω⟩ := ratio_recip_complex E (e := f) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.complexWith E).powDefined (f * v) m := by simp only [hv]
  have e0 : f ≠ 0 := left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (Laws.complexWith E).pow_add_two w1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  obtain ⟨d1, f1⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := 2 * n) (q := -2 * n) (by simp only [hv]) (by ring)
  obtain ⟨⟨g1, g2⟩, g3⟩ := (Laws.complexWith E).whole_part_recip j e0 v0 hu w1
  rw [w2, inv_mul_cancel_right₀ w3] at g3
  have g4 := (Laws.complexWith E).pow.int_defined f j e0
  rw [(Laws.complexWith E).pow.pow_int]
  rw [w2, w5]
  generalize (PowerExt.complexWith E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [kd, g1, g2, g4, v0, not_false_eq_true, or_true, and_self], by linear_combination (-1) * g3⟩, ?_, ?_⟩
  · simp only [hv, d0, d1, f0, f1, w4, w6, not_false_eq_true, and_self, or_true]
  · simp only [f0, f1]
    field_simp

theorem rule79_corrected_v2fractional_real : CRule.HoldsFX rule79_corrected.heads rule79_corrected .real := by
  refine ⟨by simp [Supported, rule79_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule79, rule79_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, withExt_abs, withExt_abs_defined, true_and, and_true] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain rfl := hc
  obtain ⟨ω, hω⟩ := ratio_recip_real E (e := f) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => by simp only [hv])
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.realWith E).powDefined (f * v) m := by simp only [hv]
  have e0 : f ≠ 0 := left_ne_zero_of_mul ((Laws.realWith E).pow.ne_zero _ _ hu)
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

theorem rule80_v2fractional_complex : CRule.HoldsFX rule80.heads rule80 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule80.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule80] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  generalize (Interp.complex.withExt E).ext.fn "k" [m] = k at hc ⊢
  obtain ⟨⟨kd, j, rfl⟩, rfl⟩ := hc
  obtain ⟨ω, hω⟩ := ratio_recip_complex E (e := f) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.complexWith E).powDefined (f * v) m := by simp only [hv]
  have e0 : f ≠ 0 := left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (Laws.complexWith E).pow_add_two w1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  obtain ⟨d1, f1⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := 2 * n) (q := -2 * n) (by simp only [hv]) (by ring)
  obtain ⟨⟨g1, g2⟩, g3⟩ := (Laws.complexWith E).whole_part_recip j e0 v0 hu w1
  rw [w2, inv_mul_cancel_right₀ w3] at g3
  have g4 := (Laws.complexWith E).pow.int_defined f j e0
  rw [(Laws.complexWith E).pow.pow_int]
  rw [w2, w5]
  generalize (PowerExt.complexWith E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [kd, g1, g2, g4, v0, not_false_eq_true, or_true, and_self], by linear_combination (-1) * g3⟩, ?_, ?_⟩
  · simp only [hv, d0, d1, f0, f1, w4, w6, not_false_eq_true, and_self, or_true]
  · simp only [f0, f1]
    field_simp

theorem rule80_corrected_v2fractional_real : CRule.HoldsFX rule80_corrected.heads rule80_corrected .real := by
  refine ⟨by simp [Supported, rule80_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule80, rule80_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, withExt_abs, withExt_abs_defined, true_and, and_true] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain rfl := hc
  obtain ⟨ω, hω⟩ := ratio_recip_real E (e := f) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => by simp only [hv])
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.realWith E).powDefined (f * v) m := by simp only [hv]
  have e0 : f ≠ 0 := left_ne_zero_of_mul ((Laws.realWith E).pow.ne_zero _ _ hu)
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

theorem rule1_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals rule1.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule1] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, h1, ⟨-, j, hj⟩, n0⟩ := hc
  have hs : (m + 1) * n⁻¹ + -1 * 1 = ((j - 1 : ℤ) : 𝕜) := by push_cast; linear_combination hj
  have he : m = n * ((j - 1 : ℤ) : 𝕜) + (n - 1) := by
    push_cast; field_simp at hj; linear_combination hj
  refine ⟨P.pow f m * (n * P.pow e ((m + 1) * n⁻¹ + -1 * 1))⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨e1, -, e2⟩ := O.scale _ _ _ h1 (show P.powDefined (f * v) m by simp only [hv])
  have hn : P.powDefined v n := by simp only [hv]
  obtain ⟨u1, u2⟩ := L.alg.carry_pow L.pow (j - 1) hn hs he
  obtain ⟨k1, k2, k3⟩ := L.pow_add_scale ⟨j - 1, hs⟩ (show P.powDefined (e * P.pow v n) q by simp only [hv])
  have k4 := L.alg.ne_zero _ _ k1
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  simp only [add_assoc q]
  have w2 := (L.alg.mul_int v n 2 hn).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at w2
  norm_cast at w2
  simp only [w2] at hv ⊢
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [e1, k1, n0, k4, mul_eq_zero, or_self, not_false_eq_true, or_true, and_self]
  · simp only [hv, k2, n0, not_false_eq_true, or_true, and_self]
  · rw [e2, u2, k3]
    generalize P.pow e ((m + 1) * n⁻¹ + -1 * 1) = K at *
    field_simp

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_subst Laws.real .real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_subst Laws.complex .complex

theorem rule2_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals rule2.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule2] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, h1, ⟨-, j, hj⟩, n0⟩ := hc
  have hs : (m + 1) * n⁻¹ + -1 * 1 = ((j - 1 : ℤ) : 𝕜) := by push_cast; linear_combination hj
  have he : m = n * ((j - 1 : ℤ) : 𝕜) + (n - 1) := by
    push_cast; field_simp at hj; linear_combination hj
  refine ⟨P.pow f m * (n * P.pow e ((m + 1) * n⁻¹ + -1 * 1))⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨e1, -, e2⟩ := O.scale _ _ _ h1 (show P.powDefined (f * v) m by simp only [hv])
  have hn : P.powDefined v n := by simp only [hv]
  obtain ⟨u1, u2⟩ := L.alg.carry_pow L.pow (j - 1) hn hs he
  obtain ⟨k1, k2, k3⟩ := L.pow_add_scale ⟨j - 1, hs⟩ (show P.powDefined (e * P.pow v n) q by simp only [hv])
  have k4 := L.alg.ne_zero _ _ k1
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  simp only [add_assoc q]
  have w2 := (L.alg.mul_int v n 2 hn).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at w2
  norm_cast at w2
  simp only [w2] at hv ⊢
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [e1, k1, n0, k4, mul_eq_zero, or_self, not_false_eq_true, or_true, and_self]
  · simp only [hv, k2, n0, not_false_eq_true, or_true, and_self]
  · rw [e2, u2, k3]
    generalize P.pow e ((m + 1) * n⁻¹ + -1 * 1) = K at *
    field_simp

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_subst Laws.real .real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_subst Laws.complex .complex

theorem rule23_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (G : I.ext.Gives ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    AntiderivSubstHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals rule23.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule23] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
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

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads, Heads.greatestCommonDivisor], fun E hE => rule23_subst (Laws.realWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule23.heads]) _ rfl)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads, Heads.greatestCommonDivisor], fun E hE => rule23_subst (Laws.complexWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule23.heads]) _ rfl)⟩

theorem rule24_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (G : I.ext.Gives ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    AntiderivSubstHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals rule24.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule24] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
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

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.greatestCommonDivisor], fun E hE => rule24_subst (Laws.realWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule24.heads]) _ rfl)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.greatestCommonDivisor], fun E hE => rule24_subst (Laws.complexWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule24.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_3_4
