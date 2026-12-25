module

public import OSR.Rubi.C1.S1_1_2_3.StatedSquareRootRatio
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.2.3: substitutions of a root off the branch cut
-/

namespace OSR.Rubi.S1_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem rule32_off_cut_v2fractional_complex : CRule.HoldsFX rule32_off_cut.heads rule32_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule32_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rule32_off_cut] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
    exact ⟨.of_forall fun v => hc.1, varies_square_factor (k := -1 * b * a⁻¹) (mul_ne_zero (mul_ne_zero (by norm_num) hc.2) (inv_ne_zero hc.1)) fun v => by ring⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule32_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨a0, b0⟩ := hc
  have ni : ¬∃ n : ℤ, (1 * 4⁻¹ : ℂ) = n := by
    rintro ⟨n, hn⟩
    have h : ((1 : ℤ) : ℂ) = ((n * 4 : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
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
  refine ⟨2 * (Interp.complex.withExt E).root (-1 * b * t ^ 2 * a⁻¹) 2 * t⁻¹, fun v => 4⁻¹ * (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 4⁻¹) * (2 * b * v) * (a + b * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v ⟨h, hs⟩ ⟨D1, v0⟩ hC
  obtain ⟨y1, hd, y0, yk, yn, -⟩ := natural_root_complex E (k := 4) (by norm_num) (κ := 4) (by norm_num) (hD v) D1
  have D0 := Complex.slitPlane_ne_zero D1
  have r1 : (Interp.complex.withExt E).rootDefined (-1 * b * v ^ 2 * a⁻¹) 2 := root_defined_slit E hs
  have sq := Q.sq _ r1
  have r0 : (Interp.complex.withExt E).root (-1 * b * v ^ 2 * a⁻¹) 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hs (by rw [← sq, h]; simp)
  have yi : 1 + -1 * (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 4⁻¹) ^ 4 * a⁻¹ = -1 * b * v ^ 2 * a⁻¹ := by rw [yk]; field_simp; ring
  have hC' : 2 * (Interp.complex.withExt E).root (-1 * b * v ^ 2 * a⁻¹) 2 * v⁻¹ = 2 * (Interp.complex.withExt E).root (-1 * b * t ^ 2 * a⁻¹) 2 * t⁻¹ := by linear_combination 2 * hC
  simp only [yi]
  have e1 : b * c + -1 * a * d + d * (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 4⁻¹) ^ 4 = b * (c + d * v ^ 2) := by rw [yk]; ring
  have h0 := right_ne_zero_of_mul h.2
  simp only [e1]
  rw [← hC']
  refine ⟨⟨.inr y1, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) y0) (mul_ne_zero (mul_ne_zero two_ne_zero b0) v0)) (inv_ne_zero D0)⟩,
    ⟨⟨⟨a0, r1⟩, v0⟩, rfl⟩, ⟨⟨a0, r1⟩, mul_ne_zero r0 (mul_ne_zero b0 h0)⟩, ?_⟩
  generalize (PowerExt.complexWith E).pow (a + b * v ^ 2) (1 * 4⁻¹) = Y at y0 yk ⊢
  rw [← yk]
  generalize (Interp.complex.withExt E).root (-1 * b * v ^ 2 * a⁻¹) 2 = R at r0 ⊢
  generalize c + d * v ^ 2 = Z at h0 ⊢
  field_simp
  norm_num

theorem rule34_off_cut_v2fractional_complex : CRule.HoldsFX rule34_off_cut.heads rule34_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule34_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rule34_off_cut] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
    exact ⟨.of_forall fun v => hc.1, varies_square_factor (k := -1 * b * a⁻¹) (mul_ne_zero (mul_ne_zero (by norm_num) hc.2) (inv_ne_zero hc.1)) fun v => by ring⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule34_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨a0, b0⟩ := hc
  have hC := root_ratio_const (t := t) (u := fun v => v) (u' := fun _ => 1) (s := -1 * b * a⁻¹) (G := fun v => -1 * b * v ^ 2 * a⁻¹) Q (mul_ne_zero (mul_ne_zero (by norm_num) b0) (inv_ne_zero a0))
    (fun v => by ring) (by
      filter_upwards [hF] with v h1
      exact ⟨hasDerivAt_id' v, root_defined_slit E h1.2, by rintro rfl; exact Complex.slitPlane_ne_zero h1.2 (by simp)⟩)
  refine ⟨(Interp.complex.withExt E).root (-1 * b * t ^ 2 * a⁻¹) 2 * (2 * t)⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF, hC] with v ⟨h, hs⟩ hC
  have v0 : v ≠ 0 := by rintro rfl; exact Complex.slitPlane_ne_zero hs (by simp)
  have r1 : (Interp.complex.withExt E).rootDefined (-1 * b * v ^ 2 * a⁻¹) 2 := root_defined_slit E hs
  have sq := Q.sq _ r1
  have r0 : (Interp.complex.withExt E).root (-1 * b * v ^ 2 * a⁻¹) 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hs (by rw [← sq, h]; simp)
  have hC' : (Interp.complex.withExt E).root (-1 * b * v ^ 2 * a⁻¹) 2 * (2 * v)⁻¹ = (Interp.complex.withExt E).root (-1 * b * t ^ 2 * a⁻¹) 2 * (2 * t)⁻¹ := by linear_combination 2⁻¹ * hC
  have P0 := left_ne_zero_of_mul h.2
  have h0 := right_ne_zero_of_mul h.2
  rw [← hC']
  refine ⟨⟨(hasStrictDerivAt_pow 2 v).congr_deriv (by simp), mul_ne_zero two_ne_zero v0⟩, ⟨⟨⟨a0, r1⟩, mul_ne_zero two_ne_zero v0⟩, rfl⟩,
    ⟨⟨⟨a0, r1⟩, h.1⟩, mul_ne_zero (mul_ne_zero r0 P0) h0⟩, ?_⟩
  generalize (Interp.complex.withExt E).root (-1 * b * v ^ 2 * a⁻¹) 2 = R at r0 ⊢
  generalize (PowerExt.complexWith E).pow _ _ = Y at P0 ⊢
  generalize c + d * v ^ 2 = Z at h0 ⊢
  field_simp

end OSR.Rubi.S1_1_2_3
