module

public import OSR.Rubi.C1.S1_4_1.Stated
public import OSR.Rubi.C1.S1_4_1.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.4.1: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule68_subst (L : Laws I P) (O : NearLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule68.conditions rule68.body rule68.result rule68.integrals rule68.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule68] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
  have d0 := hc
  refine ⟨-c, fun v => -c * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := by simp only [hv, ne_eq, not_false_eq_true]
  have y0 : c * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w6 : ¬(c * v⁻¹) ^ 2 = 0 := pow_ne_zero 2 y0
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip c v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, by ring, ?_, ?_⟩
  · simp only [hv, w6, not_false_eq_true, and_self]
  · field_simp

theorem rule68_fractional_real : rule68.HoldsF .real := rule68_subst Laws.real .real .real

theorem rule68_fractional_complex : rule68.HoldsF .complex := rule68_subst Laws.complex .complex .complex

theorem rule71_subst (L : Laws I P) (O : NearLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule71.conditions rule71.body rule71.result rule71.integrals rule71.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule71] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, d0⟩ := hc
  refine ⟨-d, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := by simp only [hv, ne_eq, not_false_eq_true]
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w6 : ¬(d * v⁻¹) ^ 2 = 0 := pow_ne_zero 2 y0
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, by ring, ?_, ?_⟩
  · simp only [hv, w6, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rule71_fractional_real : rule71.HoldsF .real := rule71_subst Laws.real .real .real

theorem rule71_fractional_complex : rule71.HoldsF .complex := rule71_subst Laws.complex .complex .complex

theorem rule74_subst (L : Laws I P) (O : NearLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule74.conditions rule74.body rule74.result rule74.integrals rule74.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule74] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, hn, d0⟩ := hc
  refine ⟨-d, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := by simp only [hv, ne_eq, not_false_eq_true]
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have hk : P.powDefined v (-2 * n) := by simp only [hv]
  have hj : P.powDefined v (2 * n) := by
    have := L.dom_neg hk
    rwa [show -(-2 * n) = 2 * n by ring] at this
  obtain ⟨z1, z2, z3⟩ := L.pow_scaled_recip O J d0 hn hj
  have z4 := L.alg.ne_zero _ _ z1
  have z5 : P.pow v (-2 * n) = (P.pow v (2 * n))⁻¹ := by
    rw [show -2 * n = -(2 * n) by ring]; exact L.pow_neg hj
  have z6 : ∀ k : 𝕜, k * (P.pow d (2 * n))⁻¹ * P.pow (d * v⁻¹) (2 * n) = k * P.pow v (-2 * n) := fun k => by
    rw [z3, z5]; field_simp
  simp only [z6]
  have w6 : ¬(d * v⁻¹) ^ 2 = 0 := pow_ne_zero 2 y0
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, by ring, ?_, ?_⟩
  · simp only [hv, z1, z2, z4, w6, y0, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rule74_fractional_real : rule74.HoldsF .real := rule74_subst Laws.real .real .real

theorem rule74_fractional_complex : rule74.HoldsF .complex := rule74_subst Laws.complex .complex .complex

theorem rule69_subst (L : Laws I P) (O : NearLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule69.conditions rule69.body rule69.result rule69.integrals rule69.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule69] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "m" = m at hc hF ⊢
  obtain ⟨hm, d0⟩ := hc
  refine ⟨-(P.pow c m * c), fun v => -c * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hx : P.powDefined v m := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ hx
  obtain ⟨u1, w1, u2⟩ := L.pow_scaled_recip O J d0 hm hx
  have u3 := L.shift (e := m + 1) 1 1 u1 rfl (by push_cast; ring) rfl
  simp only [zpow_one] at u3
  have u4 := L.alg.ne_zero _ _ u1
  have u5 := L.alg.ne_zero _ _ hx
  have y0 : c * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  obtain ⟨w4, w5⟩ := L.pow_add_two w1
  rw [w5, u2, u3.2]
  have w6 : ¬P.pow c m * (P.pow v m)⁻¹ * (c * v⁻¹) ^ 2 = 0 :=
    mul_ne_zero (mul_ne_zero u4 (inv_ne_zero u5)) (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip c v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨u3.1, by ring⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self]
  · field_simp

theorem rule69_fractional_real : rule69.HoldsF .real := rule69_subst Laws.real .real .real

theorem rule69_fractional_complex : rule69.HoldsF .complex := rule69_subst Laws.complex .complex .complex

theorem rule72_subst (L : Laws I P) (O : NearLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule72.conditions rule72.body rule72.result rule72.integrals rule72.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule72] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "m" = m, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, hm, d0⟩ := hc
  refine ⟨-(P.pow d m * d), fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hx : P.powDefined v m := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ hx
  obtain ⟨u1, w1, u2⟩ := L.pow_scaled_recip O J d0 hm hx
  have u3 := L.shift (e := m + 1) 1 1 u1 rfl (by push_cast; ring) rfl
  simp only [zpow_one] at u3
  have u4 := L.alg.ne_zero _ _ u1
  have u5 := L.alg.ne_zero _ _ hx
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  obtain ⟨w4, w5⟩ := L.pow_add_two w1
  rw [w5, u2, u3.2]
  have w6 : ¬P.pow d m * (P.pow v m)⁻¹ * (d * v⁻¹) ^ 2 = 0 :=
    mul_ne_zero (mul_ne_zero u4 (inv_ne_zero u5)) (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨u3.1, by ring⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rule72_fractional_real : rule72.HoldsF .real := rule72_subst Laws.real .real .real

theorem rule72_fractional_complex : rule72.HoldsF .complex := rule72_subst Laws.complex .complex .complex

theorem rule75_subst (L : Laws I P) (O : NearLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule75.conditions rule75.body rule75.result rule75.integrals rule75.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule75] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "m" = m, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, hm, hn, d0⟩ := hc
  refine ⟨-(P.pow d m * d), fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hx : P.powDefined v m := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ hx
  obtain ⟨u1, w1, u2⟩ := L.pow_scaled_recip O J d0 hm hx
  have u3 := L.shift (e := m + 1) 1 1 u1 rfl (by push_cast; ring) rfl
  simp only [zpow_one] at u3
  have u4 := L.alg.ne_zero _ _ u1
  have u5 := L.alg.ne_zero _ _ hx
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  obtain ⟨w4, w5⟩ := L.pow_add_two w1
  have hk : P.powDefined v (-2 * n) := by simp only [hv]
  have hj : P.powDefined v (2 * n) := by
    have := L.dom_neg hk
    rwa [show -(-2 * n) = 2 * n by ring] at this
  obtain ⟨z1, z2, z3⟩ := L.pow_scaled_recip O J d0 hn hj
  have z4 := L.alg.ne_zero _ _ z1
  have z5 : P.pow v (-2 * n) = (P.pow v (2 * n))⁻¹ := by
    rw [show -2 * n = -(2 * n) by ring]; exact L.pow_neg hj
  have z6 : ∀ k : 𝕜, k * (P.pow d (2 * n))⁻¹ * P.pow (d * v⁻¹) (2 * n) = k * P.pow v (-2 * n) := fun k => by
    rw [z3, z5]; field_simp
  simp only [z6]
  rw [w5, u2, u3.2]
  have w6 : ¬P.pow d m * (P.pow v m)⁻¹ * (d * v⁻¹) ^ 2 = 0 :=
    mul_ne_zero (mul_ne_zero u4 (inv_ne_zero u5)) (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨u3.1, by ring⟩, ?_, ?_⟩
  · simp only [hv, z1, z2, z4, w4, w6, y0, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rule75_fractional_real : rule75.HoldsF .real := rule75_subst Laws.real .real .real

theorem rule75_fractional_complex : rule75.HoldsF .complex := rule75_subst Laws.complex .complex .complex

theorem rule70_normalized_v2fractional_complex : CRule.HoldsFX rule70_normalized.heads rule70_normalized .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule70_normalized.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    refine varies_moves _ hc (by decide) (hF.mono fun v hv => ?_)
    simp only [rule70_normalized] at hv ⊢
    read_rule at hv ⊢
    simp only [hv, not_false_eq_true]
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule70_normalized] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
  have d0 := hc
  obtain ⟨ω, hω⟩ := ratio_recip_complex E (e := d) (d := c) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], hv.2⟩)
  refine ⟨-c * ω, fun v => -c * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : c * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (Laws.complexWith E).pow_add_two w1
  rw [w2, w5]
  generalize (PowerExt.complexWith E).pow (c * v⁻¹) m = Y at w3 ⊢
  have w6 : ¬Y * (c * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip c v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self]
  · field_simp

theorem rule70_normalized_corrected_v2fractional_real : CRule.HoldsFX rule70_normalized_corrected.heads rule70_normalized_corrected .real := by
  refine ⟨by simp [Supported, rule70_normalized_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule70_normalized_corrected, rule70_normalized] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true] at hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
  have d0 := hc
  obtain ⟨ω, hω⟩ := ratio_recip_real E (e := d) (d := c) (m := m) (t := t) d0 (hF.mono fun v hv => by simp only [hv])
  refine ⟨-c * ω, fun v => -c * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : c * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (Laws.realWith E).pow_add_two w1
  rw [sq_abs] at w5
  rw [w2, w5]
  generalize (PowerExt.realWith E).pow |c * v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * (c * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip c v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self]
  · field_simp

theorem rule73_normalized_v2fractional_complex : CRule.HoldsFX rule73_normalized.heads rule73_normalized .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule73_normalized.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    refine varies_moves _ hc (by decide) (hF.mono fun v hv => ?_)
    simp only [rule73_normalized] at hv ⊢
    read_rule at hv ⊢
    simp only [hv, not_false_eq_true]
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule73_normalized] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, d0⟩ := hc
  obtain ⟨ω, hω⟩ := ratio_recip_complex E (e := e) (d := d) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], hv.2⟩)
  refine ⟨-d * ω, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (Laws.complexWith E).pow_add_two w1
  rw [w2, w5]
  generalize (PowerExt.complexWith E).pow (d * v⁻¹) m = Y at w3 ⊢
  have w6 : ¬Y * (d * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rule73_normalized_corrected_v2fractional_real : CRule.HoldsFX rule73_normalized_corrected.heads rule73_normalized_corrected .real := by
  refine ⟨by simp [Supported, rule73_normalized_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule73_normalized_corrected, rule73_normalized] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true] at hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, d0⟩ := hc
  obtain ⟨ω, hω⟩ := ratio_recip_real E (e := e) (d := d) (m := m) (t := t) d0 (hF.mono fun v hv => by simp only [hv])
  refine ⟨-d * ω, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (Laws.realWith E).pow_add_two w1
  rw [sq_abs] at w5
  rw [w2, w5]
  generalize (PowerExt.realWith E).pow |d * v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * (d * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rule76_v2fractional_complex : CRule.HoldsFX rule76.heads rule76 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule76.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    refine varies_moves _ hc (by decide) (hF.mono fun v hv => ?_)
    simp only [rule76] at hv ⊢
    read_rule at hv ⊢
    simp only [hv, not_false_eq_true]
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule76] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, hn, d0⟩ := hc
  obtain ⟨ω, hω⟩ := ratio_recip_complex E (e := e) (d := d) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], hv.2⟩)
  refine ⟨-d * ω, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (Laws.complexWith E).pow_add_two w1
  have hk : (PowerExt.complexWith E).powDefined v (-2 * n) := by simp only [hv]
  have hj : (PowerExt.complexWith E).powDefined v (2 * n) := by
    have := (Laws.complexWith E).dom_neg hk
    rwa [show -(-2 * n) = 2 * n by ring] at this
  obtain ⟨z1, z2, z3⟩ := (Laws.complexWith E).pow_scaled_recip (.complexWith E) (.complexWith E) d0 hn hj
  have z4 := (Laws.complexWith E).alg.ne_zero _ _ z1
  have z5 : (PowerExt.complexWith E).pow v (-2 * n) = ((PowerExt.complexWith E).pow v (2 * n))⁻¹ := by
    rw [show -2 * n = -(2 * n) by ring]; exact (Laws.complexWith E).pow_neg hj
  have z6 : ∀ k : ℂ, k * ((PowerExt.complexWith E).pow d (2 * n))⁻¹ * (PowerExt.complexWith E).pow (d * v⁻¹) (2 * n) = k * (PowerExt.complexWith E).pow v (-2 * n) := fun k => by
    rw [z3, z5]; field_simp
  simp only [z6]
  rw [w2, w5]
  generalize (PowerExt.complexWith E).pow (d * v⁻¹) m = Y at w3 ⊢
  have w6 : ¬Y * (d * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, z1, z2, z4, w4, w6, y0, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rule76_corrected_v2fractional_real : CRule.HoldsFX rule76_corrected.heads rule76_corrected .real := by
  refine ⟨by simp [Supported, rule76_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule76_corrected, rule76] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true] at hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, hn, d0⟩ := hc
  obtain ⟨ω, hω⟩ := ratio_recip_real E (e := e) (d := d) (m := m) (t := t) d0 (hF.mono fun v hv => by simp only [hv])
  refine ⟨-d * ω, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (Laws.realWith E).pow_add_two w1
  rw [sq_abs] at w5
  have hk : (PowerExt.realWith E).powDefined v (-2 * n) := by simp only [hv]
  have hj : (PowerExt.realWith E).powDefined v (2 * n) := by
    have := (Laws.realWith E).dom_neg hk
    rwa [show -(-2 * n) = 2 * n by ring] at this
  obtain ⟨z1, z2, z3⟩ := (Laws.realWith E).pow_scaled_recip (.realWith E) (.realWith E) d0 hn hj
  have z4 := (Laws.realWith E).alg.ne_zero _ _ z1
  have z5 : (PowerExt.realWith E).pow v (-2 * n) = ((PowerExt.realWith E).pow v (2 * n))⁻¹ := by
    rw [show -2 * n = -(2 * n) by ring]; exact (Laws.realWith E).pow_neg hj
  have z6 : ∀ k : ℝ, k * ((PowerExt.realWith E).pow d (2 * n))⁻¹ * (PowerExt.realWith E).pow (d * v⁻¹) (2 * n) = k * (PowerExt.realWith E).pow v (-2 * n) := fun k => by
    rw [z3, z5]; field_simp
  simp only [z6]
  rw [w2, w5]
  generalize (PowerExt.realWith E).pow |d * v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * (d * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_recip d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, z1, z2, z4, w4, w6, y0, not_false_eq_true, and_self, or_true]
  · field_simp

end OSR.Rubi.S1_4_1
