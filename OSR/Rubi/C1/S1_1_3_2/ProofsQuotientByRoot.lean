module

public import OSR.Rubi.C1.S1_1_3_2.Stated
public import OSR.Rubi.C1.S1_1_3_2.Stated2
public import OSR.Rubi.C1.S1_1_3_2.Stated5
public import OSR.Rubi.C1.S1_1_3_2.StatedQuotientByRoot
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.MonomialOverRoot
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.2: x over a root

Rules with `y = x^(n/k)/D^(1/k)`, by `Laws.subst_local`.
-/

namespace OSR.Rubi.S1_1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule69_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P)
    (J : PowerIdentities I P) (T : AllPowers P) :
    AntiderivSubstHoldsF I P "x" rule69.conditions rule69.body rule69.result rule69.integrals rule69.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule69] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, ⟨j, rfl⟩, ⟨n0, hs⟩, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF hs ⊢
  refine ⟨P.pow a (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹), fun v => a * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined (a + b * v ^ z) p := by simp only [hv]
  have h1 := T (z : 𝕜)⁻¹ h0 hp
  have hv0 : v ≠ 0 ∨ 0 ≤ (z : ℤ) := .inl (L.pow.ne_zero v (z : 𝕜) (by simp only [hv]))
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_integrand O J (z := z) (j := j) (s := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) z0 a0 hv0
    (by exact h0) (by exact h1) (by push_cast; ring) (.inl hs)
  dsimp only at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3
  have y0 : ∀ k : ℤ, v ≠ 0 → P.powDefined (v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have v0 := fun h : P.powDefined v (j : 𝕜) => L.pow.ne_zero _ _ h
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, c8⟩
  all_goals simp only [hv, h1, R0, c1, c6, c7, n0, y0 z (L.pow.ne_zero v (z : 𝕜) (by simp only [hv])), y0 j (v0 (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rule69_fractional_real : rule69.HoldsF .real := rule69_subst Laws.real .real .real AllPowers.real

theorem rule69_fractional_complex : rule69.HoldsF .complex := rule69_subst Laws.complex .complex .complex AllPowers.complex

theorem rule71_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P)
    (J : PowerIdentities I P) (T : AllPowers P) :
    AntiderivSubstHoldsF I P "x" rule71.conditions rule71.body rule71.result rule71.integrals rule71.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule71] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, ⟨j, rfl⟩, hs, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF hs ⊢
  refine ⟨P.pow a (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹), fun v => a * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined (a + b * v ^ z) p := by simp only [hv]
  have h1 := T (z : 𝕜)⁻¹ h0 hp
  have hv0 : v ≠ 0 ∨ 0 ≤ (z : ℤ) := .inl (L.pow.ne_zero v (z : 𝕜) (by simp only [hv]))
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_integrand O J (z := z) (j := j) (s := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) z0 a0 hv0
    (by exact h0) (by exact h1) (by push_cast; ring) (hs.imp_left (·.2))
  dsimp only at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3
  have y0 : ∀ k : ℤ, v ≠ 0 → P.powDefined (v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have v0 := fun h : P.powDefined v (j : 𝕜) => L.pow.ne_zero _ _ h
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, c8⟩
  all_goals simp only [hv, h1, R0, D0, c2, c3, c4, c6, c7, n0, y0 z (L.pow.ne_zero v (z : 𝕜) (by simp only [hv])), y0 j (v0 (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rule71_fractional_real : rule71.HoldsF .real := rule71_subst Laws.real .real .real AllPowers.real

theorem rule71_fractional_complex : rule71.HoldsF .complex := rule71_subst Laws.complex .complex .complex AllPowers.complex

theorem rule71_off_cut_v2fractional_complex : CRule.HoldsFX rule71_off_cut.heads rule71_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule71_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_of_condition_near (.ne (.var "b") (.int 0)) (cutThin_bases fun env hc t _ hF e he => ?_)
      fun env hc hb v hF e he => ?_
    · obtain rfl := List.mem_singleton.1 he
      refine varies_moves _ hc (by decide) (hF.mono fun v hv => ?_)
      simp only [rule71_off_cut, rule71] at hv ⊢
      read_rule at hv ⊢
      exact ⟨hv.2.1, ((Laws.complexWith E).pow.ne_zero _ _ hv.2.2)⟩
    · obtain rfl := List.mem_singleton.1 he
      simp only [rule71_off_cut, rule71] at hc hb hF ⊢
      read_rule at hc hb hF ⊢
      have D0 := (Laws.complexWith E).pow.ne_zero _ _ hF.2.2
      have b0 : env "b" = 0 := not_not.1 hb
      simp only [b0, zero_mul, add_zero] at D0 ⊢
      rw [mul_inv_cancel₀ D0]
      exact ⟨⟨hF.2.1, D0⟩, Complex.one_mem_slitPlane⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [rule71_off_cut, rule71] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, ⟨j, rfl⟩, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF ⊢
  have key : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (a + b * v ^ z) p ∧ (PowerExt.complexWith E).powDefined (a + b * v ^ z) (z : ℂ)⁻¹ ∧
      (v ≠ 0 ∨ 0 ≤ (z : ℤ)) ∧ (PowerExt.complexWith E).powDefined (a + b * v ^ z) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h0 : (PowerExt.complexWith E).powDefined (a + b * v ^ z) p := by simp only [hv]
    have h1 := AllPowers.complexWith E (z : ℂ)⁻¹ h0 hp
    exact ⟨h0, h1, .inl (L.pow.ne_zero v (z : ℂ) (by simp only [hv])), AllPowers.complexWith E (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) h0 hp⟩
  obtain ⟨C, hC⟩ := ratio_over_complex E (D := fun v => a + b * v ^ z) (a := a) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) (((continuousAt_zpow₀ t z (key.self_of_nhds.2.2.1)).const_mul b).const_add a)
    (by filter_upwards [hF, key] with v h1 h2 using ⟨h2.2.2.2, h1.2⟩)
  refine ⟨C, fun v => a * ((PowerExt.complexWith E).pow (a + b * v ^ z) (z : ℂ)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v hv ⟨h0, h1, hv0, hs⟩ ⟨c1, c2, c3⟩
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_factor (z := z) (j := j) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) z0 a0 c2 hv0
    (by exact h0) (by exact h1) (by push_cast; ring)
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨-, c5, c8⟩ := h3
  have aD : a * (a + b * v ^ z)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, v ≠ 0 → (PowerExt.complexWith E).powDefined (v * ((PowerExt.complexWith E).pow (a + b * v ^ z) (z : ℂ)⁻¹)⁻¹) (k : ℂ) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : (PowerExt.complexWith E).powDefined (a * (a + b * v ^ z)⁻¹) ((p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) + 1) := L.pow.defined_of_eq 1 c1 (by push_cast; ring)
  have w5 : (PowerExt.complexWith E).pow (a * (a + b * v ^ z)⁻¹) ((p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) + 1) = a * (a + b * v ^ z)⁻¹ * (PowerExt.complexWith E).pow (a * (a + b * v ^ z)⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) := by
    rw [L.pow.pow_eq (p := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, ?_⟩
  on_goal 4 => rw [w5, ← c3]; exact c8
  all_goals simp only [h1, hs, R0, D0, c1, c3, w4, w6, hv, n0, y0 z (L.pow.ne_zero v (z : ℂ) (by simp only [hv])), y0 j (L.pow.ne_zero v (j : ℂ) (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rule71_both_signs_v2fractional_real : CRule.HoldsFX rule71_both_signs.heads rule71_both_signs .real := by
  refine ⟨by simp [Supported, rule71_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule71_both_signs, rule71] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, ⟨j, rfl⟩, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul, withExt_abs, withExt_abs_defined] at hF ⊢
  have key : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined (a + b * v ^ z) p ∧ (PowerExt.realWith E).powDefined (a + b * v ^ z) (z : ℝ)⁻¹ ∧
      (v ≠ 0 ∨ 0 ≤ (z : ℤ)) ∧ (PowerExt.realWith E).powDefined (a + b * v ^ z) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h0 : (PowerExt.realWith E).powDefined (a + b * v ^ z) p := by simp only [hv]
    have h1 := AllPowers.realWith E (z : ℝ)⁻¹ h0 hp
    exact ⟨h0, h1, .inl (L.pow.ne_zero v (z : ℝ) (by simp only [hv])), AllPowers.realWith E (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) h0 hp⟩
  have hC : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined |a * (a + b * v ^ z)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧ (PowerExt.realWith E).pow |a * (a + b * v ^ z)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ≠ 0 ∧
      (PowerExt.realWith E).pow |a * (a + b * v ^ z)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * (PowerExt.realWith E).pow (a + b * v ^ z) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) = |a| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) := by
    filter_upwards [key] with v hv
    exact ratio_over_real E a0 (hv.1.resolve_right fun h => hp h.2)
  refine ⟨|a| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹), fun v => a * ((PowerExt.realWith E).pow (a + b * v ^ z) (z : ℝ)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v hv ⟨h0, h1, hv0, hs⟩ ⟨c1, c2, c3⟩
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_factor (z := z) (j := j) (s := (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) z0 a0 c2 hv0
    (by exact h0) (by exact h1) (by push_cast; ring)
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨-, c5, c8⟩ := h3
  have aD : a * (a + b * v ^ z)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, v ≠ 0 → (PowerExt.realWith E).powDefined (v * ((PowerExt.realWith E).pow (a + b * v ^ z) (z : ℝ)⁻¹)⁻¹) (k : ℝ) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, ?_⟩
  on_goal 4 => rw [← c3]; exact c8
  all_goals simp only [h1, hs, R0, D0, c1, c3, c2, aD, mul_eq_zero, hv, n0, y0 z (L.pow.ne_zero v (z : ℝ) (by simp only [hv])), y0 j (L.pow.ne_zero v (j : ℝ) (by simp only [hv])), not_false_eq_true, and_self, or_true, or_self]

theorem listRule107_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P "x" listRule107.conditions listRule107.body listRule107.result listRule107.integrals listRule107.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => ReadsDenominator.eval (P := P) D (A := A) (m := "p") hq
  simp only [listRule107] at hc hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b, env "n" = n at hc hF den ⊢
  obtain ⟨hk, ⟨q₀, hq⟩, ⟨-, s, hs⟩, n0, a0⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  obtain ⟨k1, -, k2⟩ := hk.resolve_left (fun h => h ⟨q₀, hq⟩)
  simp only [d2] at k2
  simp only [k1, k2, one_mul, mul_one, true_and] at hF ⊢
  have e1 : (q₀.den : 𝕜) * ((m + 1) * n⁻¹) + -1 = (((q₀.den : ℤ) * s - q₀.num - 1 : ℤ) : 𝕜) := by
    have := Rat.cast_def (K := 𝕜) q₀
    have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
    push_cast
    rw [← hs, hq, this]
    field_simp
    ring
  have e2 : (s : 𝕜) + 1 = ((s + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have e3 : ∀ u : 𝕜, P.pow u (q₀.den : 𝕜) = u ^ q₀.den := fun u => by simpa using L.pow.pow_int u q₀.den
  simp only [e1, hs, e2, e3, L.pow.pow_int] at hF ⊢
  refine ⟨(q₀.den : 𝕜) * a ^ s * n⁻¹, fun v => n * (q₀.den : 𝕜)⁻¹ * a * (P.pow v (n * (q₀.den : 𝕜)⁻¹) *
    (P.pow (a + b * P.pow v n) (q₀.den : 𝕜)⁻¹)⁻¹) * v⁻¹ *
    (a + b * P.pow v n)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have h1 : P.powDefined (a + b * P.pow v n) p := by simp only [hv]
  have r := L.rootQuotient (b := b) hq n0 a0 hm hn h1 hs
  have r1 := L.alg.root_defined L.pow (hq ▸ h1)
  have w1 := L.quotient_exponents n0 hm hn (hq ▸ hs)
  have y0 := r.ne_zero
  have aD : a * (a + b * P.pow v n)⁻¹ ≠ 0 :=
    mul_ne_zero r.a0 (inv_ne_zero r.D0)
  have u1 := r.one_sub
  have yd : ∀ z : ℤ, _ := fun z => L.pow.int_defined _ z y0
  have ad : ∀ z : ℤ, _ := fun z => L.pow.int_defined _ z aD
  have a1' := L.pow.int_defined _ s r.a0
  have k3 := yd q₀.den
  rw [Int.cast_natCast] at k3
  have fin := r.integrand (s := s) (j := (q₀.den : ℤ) * s - q₀.num) (e := q₀.num) (by ring)
  have k0 := r.k0
  refine ⟨⟨?_, r.deriv⟩, ?_, ?_, ?_⟩
  on_goal 4 =>
    rw [w1.2.2, mul_inv_cancel_right₀ r.v0, ← L.pow_eq_root hq h1] at fin
    simp only [u1]
    exact fin
  all_goals simp only [hv, h1, r.R0, k0, r.a0, r.N0, y0, aD, a1', yd, ad, k3, u1, r1, w1.1, zpow_ne_zero, ne_eq, not_false_eq_true, and_self, or_true, true_and, and_true]

theorem listRule107_v2fractional_real : CRule.HoldsFX listRule107.heads listRule107 .real :=
  ⟨by simp [Supported, listRule107.heads, Heads.denominator], fun E hE =>
    listRule107_subst (Laws.realWith E) (hE Heads.denominator (by simp [listRule107.heads]) _ rfl)⟩

theorem listRule107_v2fractional_complex : CRule.HoldsFX listRule107.heads listRule107 .complex :=
  ⟨by simp [Supported, listRule107.heads, Heads.denominator], fun E hE =>
    listRule107_subst (Laws.complexWith E) (hE Heads.denominator (by simp [listRule107.heads]) _ rfl)⟩

theorem listRule108_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P "x" listRule108.conditions listRule108.body listRule108.result listRule108.integrals listRule108.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => ReadsDenominator.eval (P := P) D (A := A) (m := "p") hq
  simp only [listRule108] at hc hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "n" = n at hc hF den ⊢
  obtain ⟨hk, ⟨q₀, hq⟩, ⟨-, s, hs⟩, hab, n0, a10, a20⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  obtain ⟨k1, -, k2⟩ := hk.resolve_left (fun h => h ⟨q₀, hq⟩)
  simp only [d2] at k2
  simp only [k1, k2, one_mul, mul_one, true_and] at hF ⊢
  have e1 : (q₀.den : 𝕜) * ((m + 1) * (2 * n)⁻¹) + -1 = (((q₀.den : ℤ) * s - q₀.num - 1 : ℤ) : 𝕜) := by
    have := Rat.cast_def (K := 𝕜) q₀
    have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
    push_cast
    rw [← hs, hq, this]
    field_simp
    ring
  have e2 : (s : 𝕜) + 1 = ((s + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have e3 : ∀ u : 𝕜, P.pow u (q₀.den : 𝕜) = u ^ q₀.den := fun u => by simpa using L.pow.pow_int u q₀.den
  simp only [e1, hs, e2, e3, L.pow.pow_int] at hF ⊢
  refine ⟨(q₀.den : 𝕜) * (a1 * a2) ^ s * (2 * n)⁻¹, fun v => (2 * n) * (q₀.den : 𝕜)⁻¹ * (a1 * a2) * (P.pow v ((2 * n) * (q₀.den : 𝕜)⁻¹) *
    (P.pow (a1 + b1 * P.pow v n) (q₀.den : 𝕜)⁻¹ * P.pow (a2 + b2 * P.pow v n) (q₀.den : 𝕜)⁻¹)⁻¹) * v⁻¹ *
    ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have h1 : P.powDefined (a1 + b1 * P.pow v n) p := by simp only [hv]
  have h2 := hv.2.2
  have r := L.rootQuotient_pair (b₁ := b1) (b₂ := b2) hq n0 (mul_ne_zero a10 a20) hab hm hn h1 h2 hs
  have r1 := L.alg.root_defined L.pow (hq ▸ h1)
  have r2 := L.alg.root_defined L.pow (hq ▸ h2)
  have w1 := L.quotient_exponents (n := 2 * n) (mul_ne_zero two_ne_zero n0) hm (by
    have := (L.alg.mul_int _ _ 2 hn).1
    rwa [mul_comm, Int.cast_ofNat] at this) (hq ▸ hs)
  have y0 := r.ne_zero
  have aD : a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹ ≠ 0 :=
    mul_ne_zero r.a0 (inv_ne_zero r.D0)
  have u1 := r.one_sub
  have yd : ∀ z : ℤ, _ := fun z => L.pow.int_defined _ z y0
  have ad : ∀ z : ℤ, _ := fun z => L.pow.int_defined _ z aD
  have a1' := L.pow.int_defined _ s r.a0
  have k3 := yd q₀.den
  rw [Int.cast_natCast] at k3
  have fin := r.integrand (s := s) (j := (q₀.den : ℤ) * s - q₀.num) (e := q₀.num) (by ring)
  rw [← mul_assoc (-1 : 𝕜)] at u1
  have k0 := r.k0
  refine ⟨⟨?_, r.deriv⟩, ?_, ?_, ?_⟩
  on_goal 4 =>
    rw [w1.2.2, mul_inv_cancel_right₀ r.v0, mul_zpow, ← L.pow_eq_root hq h1, ← L.pow_eq_root hq h2, ← mul_assoc] at fin
    simp only [u1]
    exact fin
  all_goals simp only [r2, h2, hv, h1, r.R0, k0, r.a0, r.N0, y0, aD, a1', yd, ad, k3, u1, r1, w1.1, zpow_ne_zero, ne_eq, not_false_eq_true, and_self, or_true, true_and, and_true]

theorem listRule108_v2fractional_real : CRule.HoldsFX listRule108.heads listRule108 .real :=
  ⟨by simp [Supported, listRule108.heads, Heads.denominator], fun E hE =>
    listRule108_subst (Laws.realWith E) (hE Heads.denominator (by simp [listRule108.heads]) _ rfl)⟩

theorem listRule108_v2fractional_complex : CRule.HoldsFX listRule108.heads listRule108 .complex :=
  ⟨by simp [Supported, listRule108.heads, Heads.denominator], fun E hE =>
    listRule108_subst (Laws.complexWith E) (hE Heads.denominator (by simp [listRule108.heads]) _ rfl)⟩

theorem rule70_corrected_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P)
    (J : PowerIdentities I P) (T : AllPowers P) :
    AntiderivSubstHoldsF I P "x" rule70_corrected.conditions rule70_corrected.body rule70_corrected.result rule70_corrected.integrals rule70_corrected.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule70_corrected, rule70] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨hab, ⟨z, hz⟩, hp, ⟨j, rfl⟩, ⟨-, s, hs⟩, n0, a10, a20⟩ := hc
  simp only [hz, L.pow.pow_int, one_mul, true_and, and_true] at hs hF ⊢
  have zc : (z : 𝕜) ≠ 0 := hz ▸ mul_ne_zero two_ne_zero n0
  have a0 := mul_ne_zero a10 a20
  have key : ∀ᶠ v in 𝓝 t, P.powDefined v n ∧ P.powDefined (a1 + b1 * P.pow v n) p ∧ P.powDefined (a2 + b2 * P.pow v n) p ∧
      P.powDefined (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ ∧ P.powDefined (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹ ∧
      P.powDefined (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    filter_upwards [hF] with v hv
    have h1 : P.powDefined (a1 + b1 * P.pow v n) p := by simp only [hv]
    have h2 : P.powDefined (a2 + b2 * P.pow v n) p := by simp only [hv]
    exact ⟨by simp only [hv], h1, h2, T _ h1 hp, T _ h2 hp, T _ h1 hp, T _ h2 hp⟩
  have hs1 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 a1 := .inl ⟨s, hs⟩
  have hs2 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 a2 := .inl ⟨s, hs⟩
  have hs3 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 (a1 * a2) := by
    rcases hs1 with h | h
    · exact .inl h
    · exact hs2.imp_right fun h' => O.lt_mul _ _ h h'
  have facts : ∀ᶠ v in 𝓝 t, P.powDefined (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ≠ 0 ∧
      P.powDefined (a1 * (a1 + b1 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a2 * (a2 + b2 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧
      P.pow (a1 * (a1 + b1 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * (P.pow (a2 * (a2 + b2 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) = P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧
      P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * (P.pow (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) = P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    filter_upwards [key] with v ⟨h0, h1, h2, r1, r2, s1, s2⟩
    obtain ⟨c1, c2⟩ := O.conj (a1 + b1 * P.pow v n) (a2 + b2 * P.pow v n) a1 a2 (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) (hs1.elim .inl fun h => hs2.imp_right fun h' => ⟨h, h'⟩)
      (by linear_combination (P.pow v n) * hab)
    have c3 := c1.2 ⟨s1, s2⟩
    obtain ⟨e1, e2, e3, e4⟩ := L.scale_ratio O J hs3 a0 c3
    obtain ⟨-, f2, -, f4⟩ := L.scale_ratio O J hs1 a10 s1
    obtain ⟨-, g2, -, g4⟩ := L.scale_ratio O J hs2 a20 s2
    exact ⟨e1, e2, e3, f2, g2, by rw [f4, g4, (O.scale a1 a2 _ hs1 e1).2.2], by rw [← c2 c3, e4]⟩
  refine ⟨P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹), fun v => a1 * a2 * (P.pow (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ * P.pow (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹)⁻¹ * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹, ?_⟩
  filter_upwards [hF, key, facts] with v hv ⟨h0, h1, h2, r1, r2, s1, s2⟩ ⟨x1, w1, w2, g1, g2, g3, g4⟩
  obtain ⟨D0, R0, u1, d1⟩ := L.over_root_pair (z := z) hz n0 hab h0 r1 r2
  obtain ⟨-, -, fin⟩ := L.over_root_pair_factor (v := v) (j := j) (s := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) a0 w2 h1 h2 r1 r2 (by push_cast; ring)
  have v0 := L.pow.ne_zero _ _ h0
  have aD : (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, P.powDefined (v * (P.pow (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ * P.pow (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : P.powDefined (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ((p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) + 1) := L.pow.defined_of_eq 1 w1 (by push_cast; ring)
  have w5 : P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ((p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) + 1) = (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) * P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    rw [L.pow.pow_eq (p := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [u1]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ⟨?_, trivial⟩, ?_, ?_⟩
  on_goal 4 => rw [w5, ← g4]; exact fin
  all_goals simp only [hv, h0, h1, h2, r1, r2, s1, s2, w1, D0, R0, L.pow.ne_zero _ _ h1, L.pow.ne_zero _ _ h2, zc, n0, g1, g2, y0 z, y0 j, w4, w6, x1, not_false_eq_true, and_self, or_self, or_true, true_and, and_true]

theorem rule70_corrected_v2fractional_real : CRule.HoldsFX rule70_corrected.heads rule70_corrected .real :=
  ⟨by simp [Supported, rule70_corrected.heads], fun E _ => rule70_corrected_subst (Laws.realWith E) (.realWith E) (.realWith E) (AllPowers.realWith E)⟩

theorem rule70_corrected_v2fractional_complex : CRule.HoldsFX rule70_corrected.heads rule70_corrected .complex :=
  ⟨by simp [Supported, rule70_corrected.heads], fun E _ => rule70_corrected_subst (Laws.complexWith E) (.complexWith E) (.complexWith E) (AllPowers.complexWith E)⟩

theorem rule72_corrected_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P)
    (J : PowerIdentities I P) (T : AllPowers P) :
    AntiderivSubstHoldsF I P "x" rule72_corrected.conditions rule72_corrected.body rule72_corrected.result rule72_corrected.integrals rule72_corrected.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule72_corrected, rule72] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨hab, ⟨z, hz⟩, hp, ⟨j, rfl⟩, hs1, hs2, n0, a10, a20⟩ := hc
  simp only [hz, L.pow.pow_int, one_mul, true_and, and_true] at hs1 hs2 hF ⊢
  have zc : (z : 𝕜) ≠ 0 := hz ▸ mul_ne_zero two_ne_zero n0
  have a0 := mul_ne_zero a10 a20
  have key : ∀ᶠ v in 𝓝 t, P.powDefined v n ∧ P.powDefined (a1 + b1 * P.pow v n) p ∧ P.powDefined (a2 + b2 * P.pow v n) p ∧
      P.powDefined (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ ∧ P.powDefined (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹ ∧
      P.powDefined (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    filter_upwards [hF] with v hv
    have h1 : P.powDefined (a1 + b1 * P.pow v n) p := by simp only [hv]
    have h2 : P.powDefined (a2 + b2 * P.pow v n) p := by simp only [hv]
    exact ⟨by simp only [hv], h1, h2, T _ h1 hp, T _ h2 hp, T _ h1 hp, T _ h2 hp⟩
  replace hs1 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 a1 := by simpa only [zc, ne_eq, not_false_eq_true, true_and] using hs1
  replace hs2 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 a2 := by simpa only [zc, ne_eq, not_false_eq_true, true_and] using hs2
  have hs3 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 (a1 * a2) := by
    rcases hs1 with h | h
    · exact .inl h
    · exact hs2.imp_right fun h' => O.lt_mul _ _ h h'
  have facts : ∀ᶠ v in 𝓝 t, P.powDefined (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ≠ 0 ∧
      P.powDefined (a1 * (a1 + b1 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a2 * (a2 + b2 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧
      P.pow (a1 * (a1 + b1 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * (P.pow (a2 * (a2 + b2 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) = P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧
      P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * (P.pow (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) = P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    filter_upwards [key] with v ⟨h0, h1, h2, r1, r2, s1, s2⟩
    obtain ⟨c1, c2⟩ := O.conj (a1 + b1 * P.pow v n) (a2 + b2 * P.pow v n) a1 a2 (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) (hs1.elim .inl fun h => hs2.imp_right fun h' => ⟨h, h'⟩)
      (by linear_combination (P.pow v n) * hab)
    have c3 := c1.2 ⟨s1, s2⟩
    obtain ⟨e1, e2, e3, e4⟩ := L.scale_ratio O J hs3 a0 c3
    obtain ⟨-, f2, -, f4⟩ := L.scale_ratio O J hs1 a10 s1
    obtain ⟨-, g2, -, g4⟩ := L.scale_ratio O J hs2 a20 s2
    exact ⟨e1, e2, e3, f2, g2, by rw [f4, g4, (O.scale a1 a2 _ hs1 e1).2.2], by rw [← c2 c3, e4]⟩
  refine ⟨P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹), fun v => a1 * a2 * (P.pow (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ * P.pow (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹)⁻¹ * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹, ?_⟩
  filter_upwards [hF, key, facts] with v hv ⟨h0, h1, h2, r1, r2, s1, s2⟩ ⟨x1, w1, w2, g1, g2, g3, g4⟩
  obtain ⟨D0, R0, u1, d1⟩ := L.over_root_pair (z := z) hz n0 hab h0 r1 r2
  obtain ⟨-, -, fin⟩ := L.over_root_pair_factor (v := v) (j := j) (s := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) a0 w2 h1 h2 r1 r2 (by push_cast; ring)
  have v0 := L.pow.ne_zero _ _ h0
  have aD : (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, P.powDefined (v * (P.pow (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ * P.pow (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : P.powDefined (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ((p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) + 1) := L.pow.defined_of_eq 1 w1 (by push_cast; ring)
  have w5 : P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ((p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) + 1) = (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) * P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    rw [L.pow.pow_eq (p := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [u1]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ⟨?_, by rw [← g3]; ring⟩, ?_, ?_⟩
  on_goal 4 => rw [w5, ← g4]; exact fin
  all_goals simp only [hv, h0, h1, h2, r1, r2, s1, s2, w1, D0, R0, L.pow.ne_zero _ _ h1, L.pow.ne_zero _ _ h2, zc, n0, g1, g2, y0 z, y0 j, w4, w6, x1, not_false_eq_true, and_self, or_self, or_true, true_and, and_true]

theorem rule72_corrected_v2fractional_real : CRule.HoldsFX rule72_corrected.heads rule72_corrected .real :=
  ⟨by simp [Supported, rule72_corrected.heads], fun E _ => rule72_corrected_subst (Laws.realWith E) (.realWith E) (.realWith E) (AllPowers.realWith E)⟩

theorem rule72_corrected_v2fractional_complex : CRule.HoldsFX rule72_corrected.heads rule72_corrected .complex :=
  ⟨by simp [Supported, rule72_corrected.heads], fun E _ => rule72_corrected_subst (Laws.complexWith E) (.complexWith E) (.complexWith E) (AllPowers.complexWith E)⟩

theorem rule72_corrected_off_cut_v2fractional_complex : CRule.HoldsFX rule72_corrected_off_cut.heads rule72_corrected_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule72_corrected_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_of_condition_near (.ne (.var "b1") (.int 0)) (cutThin_of_condition_near (.ne (.var "b2") (.int 0))
      (cutThin_bases fun env hc t _ hF e he => ?_) fun env hc hb v hF e he => ?_) fun env hc hb v hF e he => ?_
    · have L := Laws.complexWith E
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> refine varies_moves _ hc (by decide) (hF.mono fun v hv => ?_) <;>
        simp only [rule72_corrected_off_cut, rule72] at hv ⊢ <;> read_rule at hv ⊢
      · exact ⟨hv.1.2.1, L.pow.ne_zero _ _ hv.1.2.2⟩
      · exact ⟨hv.1.2.1, L.pow.ne_zero _ _ hv.2.2⟩
    · simp only [rule72_corrected_off_cut, rule72] at hc hb hF
      read_rule at hc hb hF
      obtain ⟨b1, hab, -, -, -, -, a10, a20⟩ := hc
      rw [not_not.1 hb, mul_zero, add_zero] at hab
      exact absurd hab (mul_ne_zero a20 b1)
    · have L := Laws.complexWith E
      simp only [rule72_corrected_off_cut, rule72] at hc hb hF
      read_rule at hc hb hF
      obtain ⟨hab, -, -, -, -, a10, a20⟩ := hc
      have b1 : env "b1" = 0 := not_not.1 hb
      have b2 : env "b2" = 0 := by
        rw [b1, mul_zero, zero_add] at hab
        exact (mul_eq_zero.1 hab).resolve_left a10
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> read_rule <;>
        simp only [b1, b2, zero_mul, add_zero, mul_inv_cancel₀ a10, mul_inv_cancel₀ a20, a10, a20, hF.1.2.1, not_false_eq_true,
          and_self, Complex.one_mem_slitPlane]
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway _ [_, _], ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [rule72_corrected_off_cut, rule72] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨hab, ⟨z, hz⟩, hp, ⟨j, rfl⟩, n0, a10, a20⟩ := hc
  simp only [hz, L.pow.pow_int, one_mul, true_and, and_true] at hF ⊢
  have zc : (z : ℂ) ≠ 0 := hz ▸ mul_ne_zero two_ne_zero n0
  have a0 := mul_ne_zero a10 a20
  have key : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v n ∧ (PowerExt.complexWith E).powDefined (a1 + b1 * (PowerExt.complexWith E).pow v n) p ∧ (PowerExt.complexWith E).powDefined (a2 + b2 * (PowerExt.complexWith E).pow v n) p ∧
      (PowerExt.complexWith E).powDefined (a1 + b1 * (PowerExt.complexWith E).pow v n) (z : ℂ)⁻¹ ∧ (PowerExt.complexWith E).powDefined (a2 + b2 * (PowerExt.complexWith E).pow v n) (z : ℂ)⁻¹ ∧
      (PowerExt.complexWith E).powDefined (a1 + b1 * (PowerExt.complexWith E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) ∧ (PowerExt.complexWith E).powDefined (a2 + b2 * (PowerExt.complexWith E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h1 : (PowerExt.complexWith E).powDefined (a1 + b1 * (PowerExt.complexWith E).pow v n) p := by simp only [hv]
    have h2 : (PowerExt.complexWith E).powDefined (a2 + b2 * (PowerExt.complexWith E).pow v n) p := by simp only [hv]
    exact ⟨by simp only [hv], h1, h2, AllPowers.complexWith E _ h1 hp, AllPowers.complexWith E _ h2 hp, AllPowers.complexWith E _ h1 hp, AllPowers.complexWith E _ h2 hp⟩
  have hn := key.self_of_nhds.1
  obtain ⟨C₁, hC₁⟩ := ratio_over_complex E (D := fun v => (a1 + b1 * (PowerExt.complexWith E).pow v n)) (a := a1) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) (((L.pow.hasStrictDerivAt hn).const_mul b1).const_add a1).hasDerivAt.continuousAt
    (by filter_upwards [hF, key] with v h1 h2 using ⟨h2.2.2.2.2.2.1, by simp only [h1]⟩)
  obtain ⟨C₂, hC₂⟩ := ratio_over_complex E (D := fun v => (a2 + b2 * (PowerExt.complexWith E).pow v n)) (a := a2) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) (((L.pow.hasStrictDerivAt hn).const_mul b2).const_add a2).hasDerivAt.continuousAt
    (by filter_upwards [hF, key] with v h1 h2 using ⟨h2.2.2.2.2.2.2, by simp only [h1]⟩)
  have facts : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (a1 * a2 * ((a1 + b1 * (PowerExt.complexWith E).pow v n) * (a2 + b2 * (PowerExt.complexWith E).pow v n))⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) ∧ (PowerExt.complexWith E).pow (a1 * a2 * ((a1 + b1 * (PowerExt.complexWith E).pow v n) * (a2 + b2 * (PowerExt.complexWith E).pow v n))⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) ≠ 0 ∧
      (PowerExt.complexWith E).powDefined (a1 * (a1 + b1 * (PowerExt.complexWith E).pow v n)⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) ∧ (PowerExt.complexWith E).powDefined (a2 * (a2 + b2 * (PowerExt.complexWith E).pow v n)⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) ∧
      (PowerExt.complexWith E).pow (a1 * (a1 + b1 * (PowerExt.complexWith E).pow v n)⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) * (PowerExt.complexWith E).pow (a1 + b1 * (PowerExt.complexWith E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) * ((PowerExt.complexWith E).pow (a2 * (a2 + b2 * (PowerExt.complexWith E).pow v n)⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) * (PowerExt.complexWith E).pow (a2 + b2 * (PowerExt.complexWith E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) = C₁ * C₂ ∧
      (PowerExt.complexWith E).pow (a1 * a2 * ((a1 + b1 * (PowerExt.complexWith E).pow v n) * (a2 + b2 * (PowerExt.complexWith E).pow v n))⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) * ((PowerExt.complexWith E).pow (a1 + b1 * (PowerExt.complexWith E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) * (PowerExt.complexWith E).pow (a2 + b2 * (PowerExt.complexWith E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) = C₁ * C₂ := by
    filter_upwards [hF, hC₁, hC₂] with v hv ⟨e1, e2, e3⟩ ⟨f1, f2, f3⟩
    obtain ⟨g1, g2⟩ := conjugate_ratio_complex E (a₁ := a1) (a₂ := a2) (D₁ := (a1 + b1 * (PowerExt.complexWith E).pow v n)) (D₂ := (a2 + b2 * (PowerExt.complexWith E).pow v n)) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹))
      (by linear_combination ((PowerExt.complexWith E).pow v n) * hab) (by simp only [hv]) (by simp only [hv])
    exact ⟨g1, by rw [g2]; exact mul_ne_zero e2 f2, e1, f1, by rw [e3, f3], by rw [g2, ← e3, ← f3]; ring⟩
  refine ⟨C₁ * C₂, fun v => a1 * a2 * ((PowerExt.complexWith E).pow (a1 + b1 * (PowerExt.complexWith E).pow v n) (z : ℂ)⁻¹ * (PowerExt.complexWith E).pow (a2 + b2 * (PowerExt.complexWith E).pow v n) (z : ℂ)⁻¹)⁻¹ * ((a1 + b1 * (PowerExt.complexWith E).pow v n) * (a2 + b2 * (PowerExt.complexWith E).pow v n))⁻¹, ?_⟩
  filter_upwards [hF, key, facts] with v hv ⟨h0, h1, h2, r1, r2, s1, s2⟩ ⟨w1, w2, g1, g2, g3, g4⟩
  obtain ⟨D0, R0, u1, d1⟩ := L.over_root_pair (z := z) hz n0 hab h0 r1 r2
  obtain ⟨-, -, fin⟩ := L.over_root_pair_factor (v := v) (j := j) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) a0 w2 h1 h2 r1 r2 (by push_cast; ring)
  have v0 := L.pow.ne_zero _ _ h0
  have aD : (a1 * a2 * ((a1 + b1 * (PowerExt.complexWith E).pow v n) * (a2 + b2 * (PowerExt.complexWith E).pow v n))⁻¹) ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, (PowerExt.complexWith E).powDefined (v * ((PowerExt.complexWith E).pow (a1 + b1 * (PowerExt.complexWith E).pow v n) (z : ℂ)⁻¹ * (PowerExt.complexWith E).pow (a2 + b2 * (PowerExt.complexWith E).pow v n) (z : ℂ)⁻¹)⁻¹) (k : ℂ) := fun k =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : (PowerExt.complexWith E).powDefined (a1 * a2 * ((a1 + b1 * (PowerExt.complexWith E).pow v n) * (a2 + b2 * (PowerExt.complexWith E).pow v n))⁻¹) ((p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) + 1) := L.pow.defined_of_eq 1 w1 (by push_cast; ring)
  have w5 : (PowerExt.complexWith E).pow (a1 * a2 * ((a1 + b1 * (PowerExt.complexWith E).pow v n) * (a2 + b2 * (PowerExt.complexWith E).pow v n))⁻¹) ((p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) + 1) = (a1 * a2 * ((a1 + b1 * (PowerExt.complexWith E).pow v n) * (a2 + b2 * (PowerExt.complexWith E).pow v n))⁻¹) * (PowerExt.complexWith E).pow (a1 * a2 * ((a1 + b1 * (PowerExt.complexWith E).pow v n) * (a2 + b2 * (PowerExt.complexWith E).pow v n))⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) := by
    rw [L.pow.pow_eq (p := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [u1]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ⟨?_, by rw [← g3]; ring⟩, ?_, ?_⟩
  on_goal 4 => rw [w5, ← g4]; exact fin
  all_goals simp only [hv, h0, h1, h2, r1, r2, s1, s2, w1, D0, R0, L.pow.ne_zero _ _ h1, L.pow.ne_zero _ _ h2, zc, n0, g1, g2, y0 z, y0 j, w4, w6, not_false_eq_true, and_self, or_self, or_true, true_and, and_true]

theorem rule72_corrected_both_signs_v2fractional_real : CRule.HoldsFX rule72_corrected_both_signs.heads rule72_corrected_both_signs .real := by
  refine ⟨by simp [Supported, rule72_corrected_both_signs.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule72_corrected_both_signs, rule72] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨hab, ⟨z, hz⟩, hp, ⟨j, rfl⟩, n0, a10, a20⟩ := hc
  simp only [hz, L.pow.pow_int, one_mul, true_and, and_true, withExt_abs, withExt_abs_defined] at hF ⊢
  have zc : (z : ℝ) ≠ 0 := hz ▸ mul_ne_zero two_ne_zero n0
  have a0 := mul_ne_zero a10 a20
  have key : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined v n ∧ (PowerExt.realWith E).powDefined (a1 + b1 * (PowerExt.realWith E).pow v n) p ∧ (PowerExt.realWith E).powDefined (a2 + b2 * (PowerExt.realWith E).pow v n) p ∧
      (PowerExt.realWith E).powDefined (a1 + b1 * (PowerExt.realWith E).pow v n) (z : ℝ)⁻¹ ∧ (PowerExt.realWith E).powDefined (a2 + b2 * (PowerExt.realWith E).pow v n) (z : ℝ)⁻¹ ∧
      (PowerExt.realWith E).powDefined (a1 + b1 * (PowerExt.realWith E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧ (PowerExt.realWith E).powDefined (a2 + b2 * (PowerExt.realWith E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h1 : (PowerExt.realWith E).powDefined (a1 + b1 * (PowerExt.realWith E).pow v n) p := by simp only [hv]
    have h2 : (PowerExt.realWith E).powDefined (a2 + b2 * (PowerExt.realWith E).pow v n) p := by simp only [hv]
    exact ⟨by simp only [hv], h1, h2, AllPowers.realWith E _ h1 hp, AllPowers.realWith E _ h2 hp, AllPowers.realWith E _ h1 hp, AllPowers.realWith E _ h2 hp⟩
  have facts : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined |(a1 * a2 * ((a1 + b1 * (PowerExt.realWith E).pow v n) * (a2 + b2 * (PowerExt.realWith E).pow v n))⁻¹)| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧ (PowerExt.realWith E).pow |(a1 * a2 * ((a1 + b1 * (PowerExt.realWith E).pow v n) * (a2 + b2 * (PowerExt.realWith E).pow v n))⁻¹)| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ≠ 0 ∧
      (PowerExt.realWith E).powDefined |a1 * (a1 + b1 * (PowerExt.realWith E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧ (PowerExt.realWith E).powDefined |a2 * (a2 + b2 * (PowerExt.realWith E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧
      (PowerExt.realWith E).pow |a1 * (a1 + b1 * (PowerExt.realWith E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * (PowerExt.realWith E).pow (a1 + b1 * (PowerExt.realWith E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * ((PowerExt.realWith E).pow |a2 * (a2 + b2 * (PowerExt.realWith E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * (PowerExt.realWith E).pow (a2 + b2 * (PowerExt.realWith E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) =
        |a1| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * |a2| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧
      (PowerExt.realWith E).pow |(a1 * a2 * ((a1 + b1 * (PowerExt.realWith E).pow v n) * (a2 + b2 * (PowerExt.realWith E).pow v n))⁻¹)| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * ((PowerExt.realWith E).pow (a1 + b1 * (PowerExt.realWith E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * (PowerExt.realWith E).pow (a2 + b2 * (PowerExt.realWith E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) = |a1| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * |a2| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) := by
    filter_upwards [key] with v hv
    obtain ⟨e1, e2, e3⟩ := ratio_over_real E (s := (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) a10 (hv.2.1.resolve_right fun h => hp h.2)
    obtain ⟨f1, f2, f3⟩ := ratio_over_real E (s := (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) a20 (hv.2.2.1.resolve_right fun h => hp h.2)
    have hW : (PowerExt.realWith E).pow |(a1 * a2 * ((a1 + b1 * (PowerExt.realWith E).pow v n) * (a2 + b2 * (PowerExt.realWith E).pow v n))⁻¹)| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) = (PowerExt.realWith E).pow |a1 * (a1 + b1 * (PowerExt.realWith E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * (PowerExt.realWith E).pow |a2 * (a2 + b2 * (PowerExt.realWith E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) := by
      rw [show (a1 * a2 * ((a1 + b1 * (PowerExt.realWith E).pow v n) * (a2 + b2 * (PowerExt.realWith E).pow v n))⁻¹) = a1 * (a1 + b1 * (PowerExt.realWith E).pow v n)⁻¹ * (a2 * (a2 + b2 * (PowerExt.realWith E).pow v n)⁻¹) by rw [mul_inv]; ring, abs_mul]
      exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
    refine ⟨.inl (abs_pos.2 (mul_ne_zero a0 (inv_ne_zero (mul_ne_zero (L.pow.ne_zero _ _ hv.2.1) (L.pow.ne_zero _ _ hv.2.2.1))))),
      by rw [hW]; exact mul_ne_zero e2 f2, e1, f1, by rw [e3, f3], by rw [hW, ← e3, ← f3]; ring⟩
  refine ⟨|a1| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * |a2| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹), fun v => a1 * a2 * ((PowerExt.realWith E).pow (a1 + b1 * (PowerExt.realWith E).pow v n) (z : ℝ)⁻¹ * (PowerExt.realWith E).pow (a2 + b2 * (PowerExt.realWith E).pow v n) (z : ℝ)⁻¹)⁻¹ * ((a1 + b1 * (PowerExt.realWith E).pow v n) * (a2 + b2 * (PowerExt.realWith E).pow v n))⁻¹, ?_⟩
  filter_upwards [hF, key, facts] with v hv ⟨h0, h1, h2, r1, r2, s1, s2⟩ ⟨w1, w2, g1, g2, g3, g4⟩
  obtain ⟨D0, R0, u1, d1⟩ := L.over_root_pair (z := z) hz n0 hab h0 r1 r2
  obtain ⟨-, -, fin⟩ := L.over_root_pair_factor (v := v) (j := j) (s := (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) a0 w2 h1 h2 r1 r2 (by push_cast; ring)
  have v0 := L.pow.ne_zero _ _ h0
  have aD : (a1 * a2 * ((a1 + b1 * (PowerExt.realWith E).pow v n) * (a2 + b2 * (PowerExt.realWith E).pow v n))⁻¹) ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, (PowerExt.realWith E).powDefined (v * ((PowerExt.realWith E).pow (a1 + b1 * (PowerExt.realWith E).pow v n) (z : ℝ)⁻¹ * (PowerExt.realWith E).pow (a2 + b2 * (PowerExt.realWith E).pow v n) (z : ℝ)⁻¹)⁻¹) (k : ℝ) := fun k =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [u1]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ⟨?_, by rw [← g3]; ring⟩, ?_, ?_⟩
  on_goal 4 => rw [← g4]; exact fin
  all_goals simp only [hv, h0, h1, h2, r1, r2, s1, s2, w1, D0, R0, L.pow.ne_zero _ _ h1, L.pow.ne_zero _ _ h2, zc, n0, g1, g2, y0 z, y0 j, w2, aD, mul_eq_zero, not_false_eq_true, and_self, or_self, or_true, true_and, and_true]

end OSR.Rubi.S1_1_3_2
