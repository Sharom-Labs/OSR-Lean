module

public import OSR.Rubi.C1.S1_1_3_2.StatedMonomialRoot
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteMonomial
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.MonomialTower
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.2: monomials under a power, for both signs of `x`
-/

namespace OSR.Rubi.S1_1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem rule111_both_signs_v2fractional_real : CRule.HoldsFX rule111_both_signs.heads rule111_both_signs .real := by
  refine ⟨by simp [Supported, rule111_both_signs.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule111_both_signs] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "d" = d, env "m" = m at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined] at hF ⊢
  have hn := hc
  have t0 : t ≠ 0 := by
    obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hF.self_of_nhds
    exact L.pow.ne_zero _ _ h1
  obtain ⟨s, s0, hs⟩ := abs_eq_mul_near (U := fun v => v) continuousAt_id t0
  have hm := abs_power_ratio (d := d) (t := t) (m := m) (by obtain ⟨h0, _⟩ := hF.self_of_nhds; exact h0)
  refine ⟨s⁻¹ * ((PowerExt.realWith E).pow (d * t) m * ((PowerExt.realWith E).pow (|d| * |t|) m)⁻¹), fun v => |v| * v⁻¹, ?_⟩
  filter_upwards [hF, hs, hm, eventually_ne_nhds t0] with v ⟨h0, ⟨h1, h2⟩, h3⟩ hs hm v0
  obtain ⟨c0, -, e⟩ := abs_monomial hn h1 h2
  change (PowerExt.realWith E).pow (c * (PowerExt.realWith E).pow v q) n = (PowerExt.realWith E).pow |c| n * (PowerExt.realWith E).pow |v| (n * q) at e
  have a0 := abs_pos.2 v0
  have ab : ∀ p, (PowerExt.realWith E).powDefined |v| p := fun p => .inl a0
  have ac : ∀ p, (PowerExt.realWith E).powDefined |c| p := fun p => .inl (abs_pos.2 c0)
  have hs' : v * |v|⁻¹ = s⁻¹ := by rw [hs]; field_simp
  have hd := abs_root_deriv (r := 1) v0
  simp only [PowerCalc.pow_one Laws.real.pow, one_mul] at hd
  have dv := L.pow.ne_zero _ _ h0
  have d0 := left_ne_zero_of_mul dv
  have dd : (PowerExt.realWith E).powDefined (|d| * |v|) m := .inl (mul_pos (abs_pos.2 d0) a0)
  have Z0 := L.alg.ne_zero _ _ dd
  change (PowerExt.realWith E).pow (d * v) m * ((PowerExt.realWith E).pow (|d| * |v|) m)⁻¹ = (PowerExt.realWith E).pow (d * t) m * ((PowerExt.realWith E).pow (|d| * |t|) m)⁻¹ at hm
  have hC : v * |v|⁻¹ * (PowerExt.realWith E).pow (d * v) m * ((PowerExt.realWith E).pow (|d| * |v|) m)⁻¹ = s⁻¹ * ((PowerExt.realWith E).pow (d * t) m * ((PowerExt.realWith E).pow (|d| * |t|) m)⁻¹) := by rw [hs', ← hm]; ring
  have e2 : b * (PowerExt.realWith E).pow |c| n * (PowerExt.realWith E).pow |v| (n * q) = b * (PowerExt.realWith E).pow (c * (PowerExt.realWith E).pow v q) n := by rw [e]; ring
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · trivial
  · simp only [ab, ac, e2, h3, a0.ne', v0, dd, Z0, h0, mul_eq_zero, inv_eq_zero, or_false, not_false_eq_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, dd, Z0, h0, not_false_eq_true, and_self, or_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, dd, Z0, h0, not_false_eq_true, and_self, or_true]
  · rw [e2, ← hC]
    generalize (PowerExt.realWith E).pow (a + _) p = X
    generalize (PowerExt.realWith E).pow (|d| * |v|) m = Z at Z0 ⊢
    have a1 := a0.ne'
    generalize |v| = w at a1 ⊢
    field_simp

theorem rule110_both_signs_v2fractional_real : CRule.HoldsFX rule110_both_signs.heads rule110_both_signs .real := by
  refine ⟨by simp [Supported, rule110_both_signs.heads, Heads.denominator], fun E hE => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule110_both_signs] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "d" = d, env "m" = m at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined] at hF ⊢
  obtain ⟨⟨q₀, rfl⟩, hn⟩ := hc
  obtain ⟨n1, n2⟩ : (Interp.real.withExt E).ext.headDefined ⟨"rubi1", "Denominator"⟩ [(q₀ : ℝ)] ∧
      (Interp.real.withExt E).ext.head ⟨"rubi1", "Denominator"⟩ [(q₀ : ℝ)] = q₀.den := by
    obtain ⟨h₁, h₂⟩ := hE Heads.denominator (by simp [rule110_both_signs.heads]) _ rfl [(q₀ : ℝ)]
    exact ⟨h₂.2 ⟨q₀, rfl⟩, h₁.trans (by simp [Heads.ratValue?_cast])⟩
  simp only [n1, n2, one_mul] at hF ⊢
  have k0 : (q₀.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  generalize (q₀.den : ℝ) = κ at k0 ⊢
  have t0 : t ≠ 0 := by
    obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hF.self_of_nhds
    exact L.pow.ne_zero _ _ h1
  obtain ⟨s, s0, hs⟩ := abs_eq_mul_near (U := fun v => v) continuousAt_id t0
  have hm := abs_power_ratio (d := d) (t := t) (m := m) (by obtain ⟨h0, _⟩ := hF.self_of_nhds; exact h0)
  refine ⟨s⁻¹ * ((PowerExt.realWith E).pow (d * t) m * ((PowerExt.realWith E).pow (|d| * |t|) m)⁻¹), fun v => κ⁻¹ * (PowerExt.realWith E).pow |v| κ⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, hs, hm, eventually_ne_nhds t0] with v ⟨h0, ⟨h1, h2⟩, h3⟩ hs hm v0
  obtain ⟨c0, -, e⟩ := abs_monomial hn h1 h2
  change (PowerExt.realWith E).pow (c * (PowerExt.realWith E).pow v q) (q₀ : ℝ) = (PowerExt.realWith E).pow |c| (q₀ : ℝ) * (PowerExt.realWith E).pow |v| ((q₀ : ℝ) * q) at e
  have a0 := abs_pos.2 v0
  have ab : ∀ p, (PowerExt.realWith E).powDefined |v| p := fun p => .inl a0
  have ac : ∀ p, (PowerExt.realWith E).powDefined |c| p := fun p => .inl (abs_pos.2 c0)
  have hs' : v * |v|⁻¹ = s⁻¹ := by rw [hs]; field_simp
  have Y0 : 0 < (PowerExt.realWith E).pow |v| κ⁻¹ := Real.rpow_pos_of_pos a0 _
  have yd : ∀ p, (PowerExt.realWith E).powDefined ((PowerExt.realWith E).pow |v| κ⁻¹) p := fun p => .inl Y0
  have T : ∀ p, (PowerExt.realWith E).pow ((PowerExt.realWith E).pow |v| κ⁻¹) p = (PowerExt.realWith E).pow |v| (κ⁻¹ * p) := fun p => (TowerAt.real a0 κ⁻¹ p).2
  have T1 : (PowerExt.realWith E).pow ((PowerExt.realWith E).pow |v| κ⁻¹) κ = |v| := by rw [T, inv_mul_cancel₀ k0]; exact L.pow.pow_one _
  have T2 : (PowerExt.realWith E).pow ((PowerExt.realWith E).pow |v| κ⁻¹) (κ + -1) = |v| * ((PowerExt.realWith E).pow |v| κ⁻¹)⁻¹ := by
    rw [L.pow.pow_eq (p := κ) (q := κ + -1) (-1) Y0.ne' (by push_cast; rfl), T1, zpow_neg_one]
  have hd := abs_root_deriv (r := κ⁻¹) v0
  simp only [T1, T2]
  have dv := L.pow.ne_zero _ _ h0
  have d0 := left_ne_zero_of_mul dv
  have dd : (PowerExt.realWith E).powDefined (|d| * |v|) m := .inl (mul_pos (abs_pos.2 d0) a0)
  have Z0 := L.alg.ne_zero _ _ dd
  change (PowerExt.realWith E).pow (d * v) m * ((PowerExt.realWith E).pow (|d| * |v|) m)⁻¹ = (PowerExt.realWith E).pow (d * t) m * ((PowerExt.realWith E).pow (|d| * |t|) m)⁻¹ at hm
  have hC : v * |v|⁻¹ * (PowerExt.realWith E).pow (d * v) m * ((PowerExt.realWith E).pow (|d| * |v|) m)⁻¹ = s⁻¹ * ((PowerExt.realWith E).pow (d * t) m * ((PowerExt.realWith E).pow (|d| * |t|) m)⁻¹) := by rw [hs', ← hm]; ring
  have e2 : b * (PowerExt.realWith E).pow |c| (q₀ : ℝ) * (PowerExt.realWith E).pow |v| ((q₀ : ℝ) * q) = b * (PowerExt.realWith E).pow (c * (PowerExt.realWith E).pow v q) (q₀ : ℝ) := by rw [e]; ring
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', dd, Z0, h0, not_false_eq_true, and_self, or_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', dd, Z0, h0, mul_eq_zero, inv_eq_zero, or_false, not_false_eq_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', dd, Z0, h0, not_false_eq_true, and_self, or_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', dd, Z0, h0, not_false_eq_true, and_self, or_true]
  · rw [e2, ← hC]
    generalize (PowerExt.realWith E).pow (a + _) p = X
    generalize (PowerExt.realWith E).pow |v| κ⁻¹ = Y at Y0 ⊢
    have Y1 := Y0.ne'
    generalize (PowerExt.realWith E).pow (|d| * |v|) m = Z at Z0 ⊢
    have a1 := a0.ne'
    generalize |v| = w at a1 ⊢
    field_simp

end OSR.Rubi.S1_1_3_2
