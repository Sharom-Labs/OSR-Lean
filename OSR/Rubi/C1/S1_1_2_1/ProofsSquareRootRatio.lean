module

public import OSR.Rubi.C1.S1_1_2_1.StatedSquareRootRatio
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.1.2.1: substitutions of a root off the branch cut
-/

namespace OSR.Rubi.S1_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem rule26_off_cut_v2fractional_complex : CRule.HoldsFX rule26_off_cut.heads rule26_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule26_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rule26_off_cut] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b at hc hF ⊢
    exact ⟨.of_forall fun v => hc.1, varies_square_factor (k := -1 * b * a⁻¹) (mul_ne_zero (mul_ne_zero (by norm_num) hc.2) (inv_ne_zero hc.1)) fun v => by ring⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule26_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  obtain ⟨a0, b0⟩ := hc
  have ni : ¬∃ n : ℤ, (3 * 4⁻¹ : ℂ) = n := by
    rintro ⟨n, hn⟩
    have h : ((3 : ℤ) : ℂ) = ((n * 4 : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
    have := Int.cast_injective h
    omega
  have hD : ∀ w : ℂ, HasStrictDerivAt (fun w : ℂ => a + b * w ^ 2) (2 * b * w) w := fun w =>
    (((hasStrictDerivAt_pow 2 w).const_mul b).const_add a).congr_deriv (by simp; ring)
  have key : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane ∧ v ≠ 0 := by
    filter_upwards [hF] with v ⟨h, hs⟩
    refine ⟨((h.1).resolve_left fun ⟨n, hn, _⟩ => ni ⟨n, hn⟩).resolve_right fun ⟨_, h⟩ => ni h, ?_⟩
    rintro rfl
    exact Complex.slitPlane_ne_zero hs (by simp)
  have hC := root_ratio_const (t := t) (u := fun v => v) (u' := fun _ => 1) (s := -1 * b * a⁻¹) (G := fun v => -1 * b * v ^ 2 * a⁻¹) Q (mul_ne_zero (mul_ne_zero (by norm_num) b0) (inv_ne_zero a0))
    (fun v => by ring) (by filter_upwards [hF, key] with v h1 h2 using ⟨hasDerivAt_id' v, root_defined_slit E h1.2, h2.2⟩)
  refine ⟨2 * (Interp.complex.withExt E).root (-1 * b * t ^ 2 * a⁻¹) 2 * (b * t)⁻¹, fun v => 4⁻¹ * (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 4⁻¹) * (2 * b * v) * (a + b * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v ⟨h, hs⟩ ⟨D1, v0⟩ hC
  obtain ⟨y1, hd, y0, yk, yn, -⟩ := natural_root_complex E (k := 4) (by norm_num) (κ := 4) (by norm_num) (hD v) D1
  have D0 := Complex.slitPlane_ne_zero D1
  have r1 : (Interp.complex.withExt E).rootDefined (-1 * b * v ^ 2 * a⁻¹) 2 := root_defined_slit E hs
  have sq := Q.sq _ r1
  have r0 : (Interp.complex.withExt E).root (-1 * b * v ^ 2 * a⁻¹) 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hs (by rw [← sq, h]; simp)
  have yi : 1 + -1 * (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 4⁻¹) ^ 4 * a⁻¹ = -1 * b * v ^ 2 * a⁻¹ := by rw [yk]; field_simp; ring
  have y2 := yn 3
  rw [Nat.cast_ofNat] at y2
  have hC' : 2 * (Interp.complex.withExt E).root (-1 * b * v ^ 2 * a⁻¹) 2 * (b * v)⁻¹ = 2 * (Interp.complex.withExt E).root (-1 * b * t ^ 2 * a⁻¹) 2 * (b * t)⁻¹ := by linear_combination (2 * b⁻¹) * hC
  simp only [yi]
  rw [← hC', y2]
  refine ⟨⟨.inr y1, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) y0) (mul_ne_zero (mul_ne_zero two_ne_zero b0) v0)) (inv_ne_zero D0)⟩,
    ⟨⟨⟨a0, r1⟩, mul_ne_zero b0 v0⟩, rfl⟩, ⟨⟨a0, r1⟩, r0⟩, ?_⟩
  generalize (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 4⁻¹) = Y at y0 yk ⊢
  rw [← yk]
  generalize (Interp.complex.withExt E).root (-1 * b * v ^ 2 * a⁻¹) 2 = R at r0 ⊢
  field_simp
  norm_num

theorem rule27_off_cut_v2fractional_complex : CRule.HoldsFX rule27_off_cut.heads rule27_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule27_off_cut.heads]) (fun E => ?_) fun E => ?_
  · exact cutThin_of_moves (by decide)
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule27_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have b0 := hc
  have ni : ¬∃ n : ℤ, (1 * 3⁻¹ : ℂ) = n := by
    rintro ⟨n, hn⟩
    have h : ((1 : ℤ) : ℂ) = ((n * 3 : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
    have := Int.cast_injective h
    omega
  have hD : ∀ w : ℂ, HasStrictDerivAt (fun w : ℂ => a + b * w ^ 2) (2 * b * w) w := fun w =>
    (((hasStrictDerivAt_pow 2 w).const_mul b).const_add a).congr_deriv (by simp; ring)
  have key : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane ∧ v ≠ 0 := by
    filter_upwards [hF] with v ⟨h, hs⟩
    refine ⟨((h.1).resolve_left fun ⟨n, hn, _⟩ => ni ⟨n, hn⟩).resolve_right fun ⟨_, h⟩ => ni h, ?_⟩
    rintro rfl
    exact Complex.slitPlane_ne_zero hs (by simp)
  have hC := root_ratio_const (t := t) (u := fun v => v) (u' := fun _ => 1) (s := b) (G := fun v => b * v ^ 2) Q hc
    (fun v => by ring) (by filter_upwards [hF, key] with v h1 h2 using ⟨hasDerivAt_id' v, root_defined_slit E h1.2, h2.2⟩)
  refine ⟨3 * (Interp.complex.withExt E).root (b * t ^ 2) 2 * (2 * b * t)⁻¹, fun v => 3⁻¹ * (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 3⁻¹) * (2 * b * v) * (a + b * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v ⟨h, hs⟩ ⟨D1, v0⟩ hC
  obtain ⟨y1, hd, y0, yk, yn, -⟩ := natural_root_complex E (k := 3) (by norm_num) (κ := 3) (by norm_num) (hD v) D1
  have D0 := Complex.slitPlane_ne_zero D1
  have r1 : (Interp.complex.withExt E).rootDefined (b * v ^ 2) 2 := root_defined_slit E hs
  have sq := Q.sq _ r1
  have r0 : (Interp.complex.withExt E).root (b * v ^ 2) 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hs (by rw [← sq, h]; simp)
  have yi : -1 * a + (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 3⁻¹) ^ 3 = b * v ^ 2 := by rw [yk]; ring
  have hC' : 3 * (Interp.complex.withExt E).root (b * v ^ 2) 2 * (2 * b * v)⁻¹ = 3 * (Interp.complex.withExt E).root (b * t ^ 2) 2 * (2 * b * t)⁻¹ := by linear_combination (3 * (2 * b)⁻¹) * hC
  simp only [yi]
  rw [← hC']
  refine ⟨⟨.inr y1, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) y0) (mul_ne_zero (mul_ne_zero two_ne_zero b0) v0)) (inv_ne_zero D0)⟩,
    ⟨⟨r1, mul_ne_zero (mul_ne_zero two_ne_zero b0) v0⟩, rfl⟩, ⟨r1, r0⟩, ?_⟩
  generalize (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 3⁻¹) = Y at y0 yk ⊢
  rw [← yk]
  generalize (Interp.complex.withExt E).root (b * v ^ 2) 2 = R at r0 ⊢
  field_simp

theorem rule28_off_cut_v2fractional_complex : CRule.HoldsFX rule28_off_cut.heads rule28_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule28_off_cut.heads]) (fun E => ?_) fun E => ?_
  · exact cutThin_of_moves (by decide)
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule28_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have b0 := hc
  have ni : ¬∃ n : ℤ, (2 * 3⁻¹ : ℂ) = n := by
    rintro ⟨n, hn⟩
    have h : ((2 : ℤ) : ℂ) = ((n * 3 : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
    have := Int.cast_injective h
    omega
  have hD : ∀ w : ℂ, HasStrictDerivAt (fun w : ℂ => a + b * w ^ 2) (2 * b * w) w := fun w =>
    (((hasStrictDerivAt_pow 2 w).const_mul b).const_add a).congr_deriv (by simp; ring)
  have key : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane ∧ v ≠ 0 := by
    filter_upwards [hF] with v ⟨h, hs⟩
    refine ⟨((h.1).resolve_left fun ⟨n, hn, _⟩ => ni ⟨n, hn⟩).resolve_right fun ⟨_, h⟩ => ni h, ?_⟩
    rintro rfl
    exact Complex.slitPlane_ne_zero hs (by simp)
  have hC := root_ratio_const (t := t) (u := fun v => v) (u' := fun _ => 1) (s := b) (G := fun v => b * v ^ 2) Q hc
    (fun v => by ring) (by filter_upwards [hF, key] with v h1 h2 using ⟨hasDerivAt_id' v, root_defined_slit E h1.2, h2.2⟩)
  refine ⟨3 * (Interp.complex.withExt E).root (b * t ^ 2) 2 * (2 * b * t)⁻¹, fun v => 3⁻¹ * (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 3⁻¹) * (2 * b * v) * (a + b * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v ⟨h, hs⟩ ⟨D1, v0⟩ hC
  obtain ⟨y1, hd, y0, yk, yn, -⟩ := natural_root_complex E (k := 3) (by norm_num) (κ := 3) (by norm_num) (hD v) D1
  have D0 := Complex.slitPlane_ne_zero D1
  have r1 : (Interp.complex.withExt E).rootDefined (b * v ^ 2) 2 := root_defined_slit E hs
  have sq := Q.sq _ r1
  have r0 : (Interp.complex.withExt E).root (b * v ^ 2) 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hs (by rw [← sq, h]; simp)
  have yi : -1 * a + (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 3⁻¹) ^ 3 = b * v ^ 2 := by rw [yk]; ring
  have y2 := yn 2
  rw [Nat.cast_ofNat] at y2
  have hC' : 3 * (Interp.complex.withExt E).root (b * v ^ 2) 2 * (2 * b * v)⁻¹ = 3 * (Interp.complex.withExt E).root (b * t ^ 2) 2 * (2 * b * t)⁻¹ := by linear_combination (3 * (2 * b)⁻¹) * hC
  simp only [yi]
  rw [← hC', y2]
  refine ⟨⟨.inr y1, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) y0) (mul_ne_zero (mul_ne_zero two_ne_zero b0) v0)) (inv_ne_zero D0)⟩,
    ⟨⟨r1, mul_ne_zero (mul_ne_zero two_ne_zero b0) v0⟩, rfl⟩, ⟨r1, r0⟩, ?_⟩
  generalize (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 3⁻¹) = Y at y0 yk ⊢
  rw [← yk]
  generalize (Interp.complex.withExt E).root (b * v ^ 2) 2 = R at r0 ⊢
  field_simp

theorem rule30_off_cut_v2fractional_complex : CRule.HoldsFX rule30_off_cut.heads rule30_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule30_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_of_condition_near (.ne (.var "b") (.int 0)) (cutThin_bases fun env hc t _ hF e he => ?_) fun env hc hb v hF e he => ?_
    all_goals obtain rfl := List.mem_singleton.1 he
    all_goals simp only [rule30_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    · generalize env "a" = a, env "b" = b at hc hF ⊢
      obtain ⟨b0, a0⟩ := hc
      have ni : ¬∃ n : ℤ, (5 * 6⁻¹ : ℂ) = n := by
        rintro ⟨n, hn⟩
        have h : ((5 : ℤ) : ℂ) = ((n * 6 : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
        have := Int.cast_injective h
        omega
      have h : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ≠ 0 := hF.mono fun v h => (h.1.resolve_left fun ⟨n, hn, _⟩ => ni ⟨n, hn⟩).elim Complex.slitPlane_ne_zero And.left
      exact ⟨h, varies_ratio a0 b0 h⟩
    · read_rule at hb
      have b0 : env "b" = 0 := not_not.1 hb
      simp only [b0, zero_mul, add_zero, mul_inv_cancel₀ hc]
      exact ⟨hc, Complex.one_mem_slitPlane⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule30_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have ni : ¬∃ n : ℤ, (5 * 6⁻¹ : ℂ) = n := by
    rintro ⟨n, hn⟩
    have h : ((5 : ℤ) : ℂ) = ((n * 6 : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
    have := Int.cast_injective h
    omega
  have a0 : a ≠ 0 := hc
  have key : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane := hF.mono fun v ⟨h, hs⟩ =>
    (h.1.resolve_left fun ⟨n, hn, _⟩ => ni ⟨n, hn⟩).resolve_right fun ⟨_, h⟩ => ni h
  obtain ⟨C, hC⟩ := ratio_over_complex E (D := fun v => a + b * v ^ 2) (a := a) (t := t) (s := 1 * 3⁻¹) (by fun_prop)
    (by filter_upwards [hF, key] with v h1 h2 using ⟨.inl h2, h1.2⟩)
  refine ⟨1 * C⁻¹, fun v => a * ((Interp.complex.withExt E).root (a + b * v ^ 2) 2)⁻¹ * (a + b * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v ⟨h, hs⟩ D1 ⟨c1, c2, c3⟩
  have D0 := Complex.slitPlane_ne_zero D1
  have r1 := root_defined_slit E D1
  have sq := Q.sq _ r1
  have r0 : (Interp.complex.withExt E).root (a + b * v ^ 2) 2 ≠ 0 := fun h => D0 (by rw [← sq, h]; simp)
  have p0 := L.alg.ne_zero (a + b * v ^ 2) (1 * 3⁻¹) (.inl D1)
  have hD : HasStrictDerivAt (fun w : ℂ => a + b * w ^ 2) (2 * b * v) v :=
    (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp; ring)
  have hd := L.strict_over_sqrt Q (hasStrictDerivAt_id v) hD r1 r0
  have e : 1 + -1 * b * (v * ((Interp.complex.withExt E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = a * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sq]; field_simp; ring
  have w1 : (PowerExt.complexWith E).powDefined (a * (a + b * v ^ 2)⁻¹) (2 * 3⁻¹) := .inl hs
  have w0 := L.alg.ne_zero _ _ w1
  have aD : a * (a + b * v ^ 2)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have w2 : (PowerExt.complexWith E).pow (a * (a + b * v ^ 2)⁻¹) (2 * 3⁻¹) * (PowerExt.complexWith E).pow (a * (a + b * v ^ 2)⁻¹) (1 * 3⁻¹) = a * (a + b * v ^ 2)⁻¹ := by
    rw [← (L.alg.add _ _ _ w1 c1).2, show (2 * 3⁻¹ + 1 * 3⁻¹ : ℂ) = 1 by norm_num, L.pow.pow_one]
  have w3 : (PowerExt.complexWith E).pow (a + b * v ^ 2) (5 * 6⁻¹) = (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 3⁻¹) * (Interp.complex.withExt E).root (a + b * v ^ 2) 2 := by
    rw [← L.pow_half _ D0, ← (L.alg.add _ _ _ (.inl D1) (.inl D1)).2]; norm_num
  simp only [e]
  rw [← c3, w3]
  refine ⟨⟨⟨r1, r0⟩, hd.congr_deriv ?_, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero r0)) (inv_ne_zero D0)⟩,
    ⟨⟨⟨⟨D0, .inr c1⟩, .inr (.inl D1)⟩, mul_ne_zero c2 p0⟩, one_mul _ |>.trans (one_mul _).symm⟩, ⟨.inr w1, w0⟩, ?_⟩
  · simp only [id]
    field_simp
    linear_combination -a * sq
  · clear hC hF hd e c3 hD sq
    generalize (PowerExt.complexWith E).pow (a * (a + b * v ^ 2)⁻¹) (2 * 3⁻¹) = X at w2 w0 ⊢
    generalize (PowerExt.complexWith E).pow (a * (a + b * v ^ 2)⁻¹) (1 * 3⁻¹) = Y at w2 c2 ⊢
    generalize (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 3⁻¹) = Z at p0 ⊢
    generalize (Interp.complex.withExt E).root (a + b * v ^ 2) 2 = R at r0 ⊢
    generalize a + b * v ^ 2 = D at w2 D0 ⊢
    field_simp at w2 ⊢
    linear_combination w2

end OSR.Rubi.S1_1_2_1
