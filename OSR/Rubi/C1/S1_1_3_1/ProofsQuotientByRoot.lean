module

public import OSR.Rubi.C1.S1_1_3_1.Stated
public import OSR.Rubi.C1.S1_1_3_1.Stated2
public import OSR.Rubi.C1.S1_1_3_1.StatedQuotientByRoot
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.1: x over a root

Rules with `y = x^(n/k)/D^(1/k)`, by `Laws.subst_local`.
-/

namespace OSR.Rubi.S1_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule33_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P)
    (J : PowerIdentities I P) (T : AllPowers P) :
    AntiderivSubstHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals rule33.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule33] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, ⟨n0, hs⟩, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF hs ⊢
  refine ⟨P.pow a (p + (z : 𝕜)⁻¹), fun v => a * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined (a + b * v ^ z) p := by simp only [hv]
  have h1 := T (z : 𝕜)⁻¹ h0 hp
  have hv0 : v ≠ 0 ∨ 0 ≤ (z : ℤ) := .inl (L.pow.ne_zero v (z : 𝕜) (by simp only [hv]))
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_integrand O J (z := z) (j := 0) (s := (p + (z : 𝕜)⁻¹)) z0 a0 hv0
    (by exact h0) (by exact h1) (by push_cast; ring) (.inl hs)
  dsimp only at h3
  simp only [zpow_zero, one_mul] at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3
  have y0 : ∀ k : ℤ, v ≠ 0 → P.powDefined (v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, c8⟩
  all_goals simp only [hv, h1, R0, c1, c6, c7, n0, y0 z (L.pow.ne_zero v (z : 𝕜) (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_subst Laws.real .real .real AllPowers.real

theorem rule33_fractional_complex : rule33.HoldsF .complex := rule33_subst Laws.complex .complex .complex AllPowers.complex

theorem rule34_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P)
    (J : PowerIdentities I P) (T : AllPowers P) :
    AntiderivSubstHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals rule34.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule34] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, hs, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF hs ⊢
  refine ⟨P.pow a (p + (z : 𝕜)⁻¹), fun v => a * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined (a + b * v ^ z) p := by simp only [hv]
  have h1 := T (z : 𝕜)⁻¹ h0 hp
  have hv0 : v ≠ 0 ∨ 0 ≤ (z : ℤ) := .inl (L.pow.ne_zero v (z : 𝕜) (by simp only [hv]))
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_integrand O J (z := z) (j := 0) (s := (p + (z : 𝕜)⁻¹)) z0 a0 hv0
    (by exact h0) (by exact h1) (by push_cast; ring) (hs.imp_left (·.2))
  dsimp only at h3
  simp only [zpow_zero, one_mul] at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3
  have y0 : ∀ k : ℤ, v ≠ 0 → P.powDefined (v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, c8⟩
  all_goals simp only [hv, h1, R0, D0, c2, c3, c4, c6, c7, n0, y0 z (L.pow.ne_zero v (z : 𝕜) (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_subst Laws.real .real .real AllPowers.real

theorem rule34_fractional_complex : rule34.HoldsF .complex := rule34_subst Laws.complex .complex .complex AllPowers.complex

theorem rule34_off_cut_v2fractional_complex : CRule.HoldsFX rule34_off_cut.heads rule34_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule34_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_of_condition_near (.ne (.var "b") (.int 0)) (cutThin_bases fun env hc t _ hF e he => ?_)
      fun env hc hb v hF e he => ?_
    · obtain rfl := List.mem_singleton.1 he
      refine varies_moves _ hc (by decide) (hF.mono fun v hv => ?_)
      simp only [rule34_off_cut, rule34] at hv ⊢
      read_rule at hv ⊢
      exact ⟨hv.1, ((Laws.complexWith E).pow.ne_zero _ _ hv.2)⟩
    · obtain rfl := List.mem_singleton.1 he
      simp only [rule34_off_cut, rule34] at hc hb hF ⊢
      read_rule at hc hb hF ⊢
      have D0 := (Laws.complexWith E).pow.ne_zero _ _ hF.2
      have b0 : env "b" = 0 := not_not.1 hb
      simp only [b0, zero_mul, add_zero] at D0 ⊢
      rw [mul_inv_cancel₀ D0]
      exact ⟨⟨hF.1, D0⟩, Complex.one_mem_slitPlane⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [rule34_off_cut, rule34] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF ⊢
  have key : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (a + b * v ^ z) p ∧ (PowerExt.complexWith E).powDefined (a + b * v ^ z) (z : ℂ)⁻¹ ∧
      (v ≠ 0 ∨ 0 ≤ (z : ℤ)) ∧ (PowerExt.complexWith E).powDefined (a + b * v ^ z) (p + (z : ℂ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h0 : (PowerExt.complexWith E).powDefined (a + b * v ^ z) p := by simp only [hv]
    have h1 := AllPowers.complexWith E (z : ℂ)⁻¹ h0 hp
    exact ⟨h0, h1, .inl (L.pow.ne_zero v (z : ℂ) (by simp only [hv])), AllPowers.complexWith E (p + (z : ℂ)⁻¹) h0 hp⟩
  obtain ⟨C, hC⟩ := ratio_over_complex E (D := fun v => a + b * v ^ z) (a := a) (s := (p + (z : ℂ)⁻¹)) (((continuousAt_zpow₀ t z (key.self_of_nhds.2.2.1)).const_mul b).const_add a)
    (by filter_upwards [hF, key] with v h1 h2 using ⟨h2.2.2.2, h1.2⟩)
  refine ⟨C, fun v => a * ((PowerExt.complexWith E).pow (a + b * v ^ z) (z : ℂ)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v hv ⟨h0, h1, hv0, hs⟩ ⟨c1, c2, c3⟩
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_factor (z := z) (j := 0) (s := (p + (z : ℂ)⁻¹)) z0 a0 c2 hv0
    (by exact h0) (by exact h1) (by push_cast; ring)
  simp only [zpow_zero, one_mul] at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨-, c5, c8⟩ := h3
  have aD : a * (a + b * v ^ z)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, v ≠ 0 → (PowerExt.complexWith E).powDefined (v * ((PowerExt.complexWith E).pow (a + b * v ^ z) (z : ℂ)⁻¹)⁻¹) (k : ℂ) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : (PowerExt.complexWith E).powDefined (a * (a + b * v ^ z)⁻¹) ((p + (z : ℂ)⁻¹) + 1) := L.pow.defined_of_eq 1 c1 (by push_cast; ring)
  have w5 : (PowerExt.complexWith E).pow (a * (a + b * v ^ z)⁻¹) ((p + (z : ℂ)⁻¹) + 1) = a * (a + b * v ^ z)⁻¹ * (PowerExt.complexWith E).pow (a * (a + b * v ^ z)⁻¹) (p + (z : ℂ)⁻¹) := by
    rw [L.pow.pow_eq (p := (p + (z : ℂ)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, ?_⟩
  on_goal 4 => rw [w5, ← c3]; exact c8
  all_goals simp only [h1, hs, R0, D0, c1, c3, w4, w6, hv, n0, y0 z (L.pow.ne_zero v (z : ℂ) (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rule34_both_signs_v2fractional_real : CRule.HoldsFX rule34_both_signs.heads rule34_both_signs .real := by
  refine ⟨by simp [Supported, rule34_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule34_both_signs, rule34] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul, withExt_abs, withExt_abs_defined] at hF ⊢
  have key : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined (a + b * v ^ z) p ∧ (PowerExt.realWith E).powDefined (a + b * v ^ z) (z : ℝ)⁻¹ ∧
      (v ≠ 0 ∨ 0 ≤ (z : ℤ)) ∧ (PowerExt.realWith E).powDefined (a + b * v ^ z) (p + (z : ℝ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h0 : (PowerExt.realWith E).powDefined (a + b * v ^ z) p := by simp only [hv]
    have h1 := AllPowers.realWith E (z : ℝ)⁻¹ h0 hp
    exact ⟨h0, h1, .inl (L.pow.ne_zero v (z : ℝ) (by simp only [hv])), AllPowers.realWith E (p + (z : ℝ)⁻¹) h0 hp⟩
  have hC : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined |a * (a + b * v ^ z)⁻¹| (p + (z : ℝ)⁻¹) ∧ (PowerExt.realWith E).pow |a * (a + b * v ^ z)⁻¹| (p + (z : ℝ)⁻¹) ≠ 0 ∧
      (PowerExt.realWith E).pow |a * (a + b * v ^ z)⁻¹| (p + (z : ℝ)⁻¹) * (PowerExt.realWith E).pow (a + b * v ^ z) (p + (z : ℝ)⁻¹) = |a| ^ (p + (z : ℝ)⁻¹) := by
    filter_upwards [key] with v hv
    exact ratio_over_real E a0 (hv.1.resolve_right fun h => hp h.2)
  refine ⟨|a| ^ (p + (z : ℝ)⁻¹), fun v => a * ((PowerExt.realWith E).pow (a + b * v ^ z) (z : ℝ)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v hv ⟨h0, h1, hv0, hs⟩ ⟨c1, c2, c3⟩
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_factor (z := z) (j := 0) (s := (p + (z : ℝ)⁻¹)) z0 a0 c2 hv0
    (by exact h0) (by exact h1) (by push_cast; ring)
  simp only [zpow_zero, one_mul] at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨-, c5, c8⟩ := h3
  have aD : a * (a + b * v ^ z)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, v ≠ 0 → (PowerExt.realWith E).powDefined (v * ((PowerExt.realWith E).pow (a + b * v ^ z) (z : ℝ)⁻¹)⁻¹) (k : ℝ) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, ?_⟩
  on_goal 4 => rw [← c3]; exact c8
  all_goals simp only [h1, hs, R0, D0, c1, c3, c2, aD, mul_eq_zero, hv, n0, y0 z (L.pow.ne_zero v (z : ℝ) (by simp only [hv])), not_false_eq_true, and_self, or_true, or_self]

end OSR.Rubi.S1_1_3_1
