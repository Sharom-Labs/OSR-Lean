module

public import OSR.Rubi.C1.S1_1_2_2.Stated2
public import OSR.Rubi.C1.S1_1_2_2.Stated4
public import OSR.Rubi.C1.S1_1_2_2.StatedQuotientByRoot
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
# Rubi section 1.1.2.2: x over a root

Rules with `y = x^(n/k)/D^(1/k)`, by `Laws.subst_local`.
-/

namespace OSR.Rubi.S1_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule29_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P)
    (J : PowerIdentities I P) (T : AllPowers P) :
    AntiderivSubstHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals rule29.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule29] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "m" = m at hc hF ⊢
  obtain ⟨hp, ⟨j, rfl⟩, hs, a0⟩ := hc
  simp only [L.pow.pow_int, one_mul] at hF hs ⊢
  refine ⟨P.pow a (p + ((j : 𝕜) + 1) * (2 : 𝕜)⁻¹), fun v => a * (P.pow (a + b * v ^ 2) (2 : 𝕜)⁻¹)⁻¹ * (a + b * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined (a + b * v ^ 2) p := by simp only [hv]
  have h1 := T (2 : 𝕜)⁻¹ h0 hp
  have hv0 : v ≠ 0 ∨ 0 ≤ (2 : ℤ) := .inr (by decide)
  have h2 := L.over_root (a := a) (b := b) (z := 2) (by decide) hv0 (by simpa using h1)
  have h3 := L.over_root_integrand O J (z := 2) (j := j) (s := (p + ((j : 𝕜) + 1) * (2 : 𝕜)⁻¹)) (by decide) a0 hv0
    (by simpa using h0) (by simpa using h1) (by push_cast; ring) (hs)
  simp only [Int.cast_ofNat, zpow_ofNat] at h2 h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3
  have y0 : ∀ k : ℤ, v ≠ 0 → P.powDefined (v * (P.pow (a + b * v ^ 2) (2 : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have v0 := fun h : P.powDefined v (j : 𝕜) => L.pow.ne_zero _ _ h
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, c8⟩
  all_goals simp only [h1, R0, D0, c2, c3, c4, c6, c7, y0 j (v0 (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_subst Laws.real .real .real AllPowers.real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_subst Laws.complex .complex .complex AllPowers.complex

theorem rule29_off_cut_v2fractional_complex : CRule.HoldsFX rule29_off_cut.heads rule29_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule29_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_of_condition_near (.ne (.var "b") (.int 0)) (cutThin_bases fun env hc t _ hF e he => ?_)
      fun env hc hb v hF e he => ?_
    · obtain rfl := List.mem_singleton.1 he
      refine varies_moves _ hc (by decide) (hF.mono fun v hv => ?_)
      simp only [rule29_off_cut, rule29] at hv ⊢
      read_rule at hv ⊢
      exact ((Laws.complexWith E).pow.ne_zero _ _ hv.2)
    · obtain rfl := List.mem_singleton.1 he
      simp only [rule29_off_cut, rule29] at hc hb hF ⊢
      read_rule at hc hb hF ⊢
      have D0 := (Laws.complexWith E).pow.ne_zero _ _ hF.2
      have b0 : env "b" = 0 := not_not.1 hb
      simp only [b0, zero_mul, add_zero] at D0 ⊢
      rw [mul_inv_cancel₀ D0]
      exact ⟨D0, Complex.one_mem_slitPlane⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [rule29_off_cut, rule29] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "m" = m at hc hF ⊢
  obtain ⟨hp, ⟨j, rfl⟩, a0⟩ := hc
  simp only [L.pow.pow_int, one_mul] at hF ⊢
  have key : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (a + b * v ^ 2) p ∧ (PowerExt.complexWith E).powDefined (a + b * v ^ 2) (2 : ℂ)⁻¹ ∧
      (v ≠ 0 ∨ 0 ≤ (2 : ℤ)) ∧ (PowerExt.complexWith E).powDefined (a + b * v ^ 2) (p + ((j : ℂ) + 1) * (2 : ℂ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h0 : (PowerExt.complexWith E).powDefined (a + b * v ^ 2) p := by simp only [hv]
    have h1 := AllPowers.complexWith E (2 : ℂ)⁻¹ h0 hp
    exact ⟨h0, h1, .inr (by decide), AllPowers.complexWith E (p + ((j : ℂ) + 1) * (2 : ℂ)⁻¹) h0 hp⟩
  obtain ⟨C, hC⟩ := ratio_over_complex E (D := fun v => a + b * v ^ 2) (a := a) (s := (p + ((j : ℂ) + 1) * (2 : ℂ)⁻¹)) (show ContinuousAt (fun v : ℂ => a + b * v ^ 2) t by fun_prop)
    (by filter_upwards [hF, key] with v h1 h2 using ⟨h2.2.2.2, h1.2⟩)
  refine ⟨C, fun v => a * ((PowerExt.complexWith E).pow (a + b * v ^ 2) (2 : ℂ)⁻¹)⁻¹ * (a + b * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v hv ⟨h0, h1, hv0, hs⟩ ⟨c1, c2, c3⟩
  have h2 := L.over_root (a := a) (b := b) (z := 2) (by decide) hv0 (by simpa using h1)
  have h3 := L.over_root_factor (z := 2) (j := j) (s := (p + ((j : ℂ) + 1) * (2 : ℂ)⁻¹)) (by decide) a0 c2 hv0
    (by simpa using h0) (by simpa using h1) (by push_cast; ring)
  simp only [Int.cast_ofNat, zpow_ofNat] at h2 h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨-, c5, c8⟩ := h3
  have aD : a * (a + b * v ^ 2)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, v ≠ 0 → (PowerExt.complexWith E).powDefined (v * ((PowerExt.complexWith E).pow (a + b * v ^ 2) (2 : ℂ)⁻¹)⁻¹) (k : ℂ) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : (PowerExt.complexWith E).powDefined (a * (a + b * v ^ 2)⁻¹) ((p + ((j : ℂ) + 1) * (2 : ℂ)⁻¹) + 1) := L.pow.defined_of_eq 1 c1 (by push_cast; ring)
  have w5 : (PowerExt.complexWith E).pow (a * (a + b * v ^ 2)⁻¹) ((p + ((j : ℂ) + 1) * (2 : ℂ)⁻¹) + 1) = a * (a + b * v ^ 2)⁻¹ * (PowerExt.complexWith E).pow (a * (a + b * v ^ 2)⁻¹) (p + ((j : ℂ) + 1) * (2 : ℂ)⁻¹) := by
    rw [L.pow.pow_eq (p := (p + ((j : ℂ) + 1) * (2 : ℂ)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, ?_⟩
  on_goal 4 => rw [w5, ← c3]; exact c8
  all_goals simp only [h1, hs, R0, D0, c1, c3, w4, w6, y0 j (L.pow.ne_zero v (j : ℂ) (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rule29_both_signs_v2fractional_real : CRule.HoldsFX rule29_both_signs.heads rule29_both_signs .real := by
  refine ⟨by simp [Supported, rule29_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule29_both_signs, rule29] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "m" = m at hc hF ⊢
  obtain ⟨hp, ⟨j, rfl⟩, a0⟩ := hc
  simp only [L.pow.pow_int, one_mul, withExt_abs, withExt_abs_defined] at hF ⊢
  have key : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined (a + b * v ^ 2) p ∧ (PowerExt.realWith E).powDefined (a + b * v ^ 2) (2 : ℝ)⁻¹ ∧
      (v ≠ 0 ∨ 0 ≤ (2 : ℤ)) ∧ (PowerExt.realWith E).powDefined (a + b * v ^ 2) (p + ((j : ℝ) + 1) * (2 : ℝ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h0 : (PowerExt.realWith E).powDefined (a + b * v ^ 2) p := by simp only [hv]
    have h1 := AllPowers.realWith E (2 : ℝ)⁻¹ h0 hp
    exact ⟨h0, h1, .inr (by decide), AllPowers.realWith E (p + ((j : ℝ) + 1) * (2 : ℝ)⁻¹) h0 hp⟩
  have hC : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined |a * (a + b * v ^ 2)⁻¹| (p + ((j : ℝ) + 1) * (2 : ℝ)⁻¹) ∧ (PowerExt.realWith E).pow |a * (a + b * v ^ 2)⁻¹| (p + ((j : ℝ) + 1) * (2 : ℝ)⁻¹) ≠ 0 ∧
      (PowerExt.realWith E).pow |a * (a + b * v ^ 2)⁻¹| (p + ((j : ℝ) + 1) * (2 : ℝ)⁻¹) * (PowerExt.realWith E).pow (a + b * v ^ 2) (p + ((j : ℝ) + 1) * (2 : ℝ)⁻¹) = |a| ^ (p + ((j : ℝ) + 1) * (2 : ℝ)⁻¹) := by
    filter_upwards [key] with v hv
    exact ratio_over_real E a0 (hv.1.resolve_right fun h => hp h.2)
  refine ⟨|a| ^ (p + ((j : ℝ) + 1) * (2 : ℝ)⁻¹), fun v => a * ((PowerExt.realWith E).pow (a + b * v ^ 2) (2 : ℝ)⁻¹)⁻¹ * (a + b * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v hv ⟨h0, h1, hv0, hs⟩ ⟨c1, c2, c3⟩
  have h2 := L.over_root (a := a) (b := b) (z := 2) (by decide) hv0 (by simpa using h1)
  have h3 := L.over_root_factor (z := 2) (j := j) (s := (p + ((j : ℝ) + 1) * (2 : ℝ)⁻¹)) (by decide) a0 c2 hv0
    (by simpa using h0) (by simpa using h1) (by push_cast; ring)
  simp only [Int.cast_ofNat, zpow_ofNat] at h2 h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨-, c5, c8⟩ := h3
  have aD : a * (a + b * v ^ 2)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, v ≠ 0 → (PowerExt.realWith E).powDefined (v * ((PowerExt.realWith E).pow (a + b * v ^ 2) (2 : ℝ)⁻¹)⁻¹) (k : ℝ) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, ?_⟩
  on_goal 4 => rw [← c3]; exact c8
  all_goals simp only [h1, hs, R0, D0, c1, c3, c2, aD, mul_eq_zero, y0 j (L.pow.ne_zero v (j : ℝ) (by simp only [hv])), not_false_eq_true, and_self, or_true, or_self]

theorem rule33_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals rule33.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => ReadsDenominator.eval (P := P) D (A := A) (m := "p") hq
  simp only [rule33] at hc hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b at hc hF den ⊢
  obtain ⟨hk, ⟨q₀, hq⟩, ⟨s, hs⟩, a0⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  obtain ⟨k1, -, k2⟩ := hk.resolve_left (fun h => h ⟨q₀, hq⟩)
  simp only [d2] at k2
  have sq : ∀ u : 𝕜, u ^ 2 = P.pow u 2 := fun u => by simpa using (L.pow.pow_int u 2).symm
  simp only [sq, k1, k2, one_mul, mul_one, true_and] at hF ⊢
  have e1 : (q₀.den : 𝕜) * ((m + 1) * 2⁻¹) + -1 = (((q₀.den : ℤ) * s - q₀.num - 1 : ℤ) : 𝕜) := by
    have := Rat.cast_def (K := 𝕜) q₀
    have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
    push_cast
    rw [← hs, hq, this]
    field_simp
    ring
  have e2 : (s : 𝕜) + 1 = ((s + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have e3 : ∀ u : 𝕜, P.pow u (q₀.den : 𝕜) = u ^ q₀.den := fun u => by simpa using L.pow.pow_int u q₀.den
  simp only [e1, hs, e2, e3, L.pow.pow_int] at hF ⊢
  refine ⟨(q₀.den : 𝕜) * a ^ s * 2⁻¹, fun v => 2 * (q₀.den : 𝕜)⁻¹ * a * (P.pow v (2 * (q₀.den : 𝕜)⁻¹) *
    (P.pow (a + b * P.pow v 2) (q₀.den : 𝕜)⁻¹)⁻¹) * v⁻¹ *
    (a + b * P.pow v 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v 2 := by simpa using L.pow.int_defined v 2 (L.pow.ne_zero _ _ hm)
  have h1 : P.powDefined (a + b * P.pow v 2) p := by simp only [hv]
  have r := L.rootQuotient (b := b) hq two_ne_zero a0 hm hn h1 hs
  have r1 := L.alg.root_defined L.pow (hq ▸ h1)
  have w1 := L.quotient_exponents two_ne_zero hm hn (hq ▸ hs)
  have y0 := r.ne_zero
  have aD : a * (a + b * P.pow v 2)⁻¹ ≠ 0 :=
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

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads, Heads.denominator], fun E hE =>
    rule33_subst (Laws.realWith E) (hE Heads.denominator (by simp [rule33.heads]) _ rfl)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads, Heads.denominator], fun E hE =>
    rule33_subst (Laws.complexWith E) (hE Heads.denominator (by simp [rule33.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_2_2
