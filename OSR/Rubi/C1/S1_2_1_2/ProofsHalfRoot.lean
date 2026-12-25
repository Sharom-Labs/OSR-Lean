module

public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_1_2.StatedHalfRoot
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionBoundaryTerm

@[expose] public section

/-!
# Rubi section 1.2.1.2: the substitution of a square root of a linear function
-/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem rule78_v2fractional_real : CRule.HoldsFX rule78.heads rule78 .real := by
  refine ⟨by simp [Supported, rule78.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule78] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at hc hF ⊢
  have Z := PowersOfRoots.realWith E
  have hv : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => v) 1 v ∧ (Interp.real.withExt E).rootDefined v 2 ∧ v ≠ 0 :=
    hF.mono fun v h => ⟨hasStrictDerivAt_id v, root_of_pow_real E hc h.1⟩
  have hs := L.root_near hv
  refine ⟨2, fun v => 1 * (2 * (Interp.real.withExt E).root v 2)⁻¹, ?_⟩
  filter_upwards [hF, hv, hs] with v h hv ⟨r0, r2, dy⟩
  have r4 : (Interp.real.withExt E).root v 2 ^ 4 = v ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, r2]
  obtain ⟨-, vd, v0⟩ := hv
  have hm : (PowerExt.realWith E).pow ((Interp.real.withExt E).root v 2) (2 * m + 1) = (PowerExt.realWith E).pow v m * (Interp.real.withExt E).root v 2 := by
    have h1 := (L.alg.add ((Interp.real.withExt E).root v 2) (2 * m) 1 (Z.defined _ _ vd v0) (Z.defined _ _ vd v0)).2
    have h2 : (PowerExt.realWith E).pow ((Interp.real.withExt E).root v 2) 1 = (Interp.real.withExt E).root v 2 := by simpa using L.pow.pow_int ((Interp.real.withExt E).root v 2) 1
    rw [h1, h2, Z.pow _ _ vd v0]
  rw [r2, r4, hm]
  refine ⟨⟨vd, dy, by simp [r0]⟩, rfl, ⟨.inr (Z.defined _ _ vd v0), h.2⟩, ?_⟩
  have x0 := h.2.2
  field_simp

theorem rule78_v2fractional_complex : CRule.HoldsFX rule78.heads rule78 .complex := by
  refine ⟨by simp [Supported, rule78.heads], fun E _ => ?_⟩
  refine (Laws.complexWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.complexWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.complexWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.complexWith E
  simp only [rule78] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at hc hF ⊢
  have Z := PowersOfRoots.complexWith E
  have hv : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => v) 1 v ∧ (Interp.complex.withExt E).rootDefined v 2 ∧ v ≠ 0 :=
    hF.mono fun v h => ⟨hasStrictDerivAt_id v, root_of_pow_complex E hc h.1⟩
  have hs := L.root_near hv
  refine ⟨2, fun v => 1 * (2 * (Interp.complex.withExt E).root v 2)⁻¹, ?_⟩
  filter_upwards [hF, hv, hs] with v h hv ⟨r0, r2, dy⟩
  have r4 : (Interp.complex.withExt E).root v 2 ^ 4 = v ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, r2]
  obtain ⟨-, vd, v0⟩ := hv
  have hm : (PowerExt.complexWith E).pow ((Interp.complex.withExt E).root v 2) (2 * m + 1) = (PowerExt.complexWith E).pow v m * (Interp.complex.withExt E).root v 2 := by
    have h1 := (L.alg.add ((Interp.complex.withExt E).root v 2) (2 * m) 1 (Z.defined _ _ vd v0) (Z.defined _ _ vd v0)).2
    have h2 : (PowerExt.complexWith E).pow ((Interp.complex.withExt E).root v 2) 1 = (Interp.complex.withExt E).root v 2 := by simpa using L.pow.pow_int ((Interp.complex.withExt E).root v 2) 1
    rw [h1, h2, Z.pow _ _ vd v0]
  rw [r2, r4, hm]
  refine ⟨⟨vd, dy, by simp [r0]⟩, rfl, ⟨.inr (Z.defined _ _ vd v0), h.2⟩, ?_⟩
  have x0 := h.2.2
  field_simp

theorem rule80_v2fractional_real : CRule.HoldsFX rule80.heads rule80 .real := by
  refine ⟨by simp [Supported, rule80.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule80] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := NearLaws.realWith E
  obtain ⟨c1, l1, ⟨sd, D0⟩, hi⟩ := hc
  replace c1 : c < 0 := c1
  replace l1 : 0 < b ^ 2 + -1 * 4 * a * c := l1
  have c0 : c ≠ 0 := ne_of_lt c1
  have l0 : b ^ 2 + -1 * 4 * a * c ≠ 0 := ne_of_gt l1
  have s2 := L.root_sq _ sd
  have s0 : (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_facts ⟨sd, l0⟩).2.2.2
  generalize (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1
  have Xd : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined ((a + b * v + c * v ^ 2)) 2 ∧ (a + b * v + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_of_root_ne h.2
  have eR : ∀ v, (2 * c * (d + e * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := Pd.mono fun v h => by
    have hj : (∃ k : ℤ, m = k) → (PowerExt.realWith E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := fun ⟨k, hk⟩ => by rw [hk]; exact L.pow.int_defined _ k (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (L.pow.ne_zero _ _ h))
    rcases hi with hi | hi
    · exact hj hi
    · rcases h with h | h
      · exact .inl (mul_pos (mul_pos_of_neg_of_neg (by linarith) (inv_lt_zero.2 (show _ < _ from hi.2))) h)
      · exact hj h.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.pow_multiple (f' := fun _ => e) (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)
  have ws : ∀ v, (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := fun v => by ring
  have Wd : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 := Xd.mono fun v h => ⟨by simp [intValue?_eq], (mul_pos (mul_pos (by linarith) (inv_pos.2 l1)) (root_pos h.1 h.2)).le⟩
  obtain ⟨σ, σ0, -, hσ⟩ := L.root_multiple w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((Interp.real.withExt E).rootDefined (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ ((Interp.real.withExt E).rootDefined (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ 1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ (Interp.real.withExt E).root (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 = (Interp.real.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 * (Interp.real.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) = ((b + s + 2 * c * v) * (2 * s)⁻¹) * (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) := by
      have : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = -1 * c * (s ^ 2)⁻¹ := by rw [s2]
      rw [this]; field_simp; linear_combination -s2
    rw [e1] at h1 ⊢
    exact O.root_unit_factors h1 (e1 ▸ mul_ne_zero w0 h2.2) (by ring)
  have hs := L.root_near (u := fun v => ((b + s + 2 * c * v) * (2 * s)⁻¹)) (u' := fun _ => (2 * c * (2 * s)⁻¹)) (hU.mono fun v h => ⟨(((((hasStrictDerivAt_id v).const_mul (2 * c)).const_add (b + s)).mul_const (2 * s)⁻¹).congr_deriv (by simp)), h.1⟩)
  refine ⟨2 * s * σ * (c * ρ)⁻¹, fun v => (2 * c * (2 * s)⁻¹) * (2 * (Interp.real.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_facts ⟨X1, X0⟩).2.2.2
  have rV := (L.root_facts ⟨V1, V0⟩).2.2.2
  have R0 : (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * e * s * (((b + s + 2 * c * v) * (2 * s)⁻¹)) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹ = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    have h8 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero s0)
    linear_combination -h9 + (e * (b + s + 2 * c * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * h8
  obtain ⟨hv1, x1, x2⟩ := h
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := by ring
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  refine ⟨⟨⟨⟨sd, sd, mul_ne_zero two_ne_zero s0⟩, U1⟩, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero (mul_ne_zero two_ne_zero s0))) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨sd, P1⟩, l0, HW2⟩, ⟨X1, ⟨sd, D0⟩, hR⟩, mul_ne_zero (mul_ne_zero c0 rX) (mul_ne_zero ρ0 rP)⟩
  · generalize (Interp.real.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (Interp.real.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (Interp.real.withExt E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExt.realWith E).pow ((d + e * v)) m = rP at *
    field_simp
  · exact ⟨⟨⟨sd, sd, D0⟩, hR⟩, V1, rV⟩
  · generalize (Interp.real.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (Interp.real.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (Interp.real.withExt E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExt.realWith E).pow ((d + e * v)) m = rP at *
    field_simp
    linear_combination -hUV

theorem rule80_off_cut_v2fractional_complex : CRule.HoldsFX rule80_off_cut.heads rule80_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule80_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rule80_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals have O := NearLaws.complexWith E
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
    · try rw [show (PowerExt.complexWith E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
      obtain ⟨c0, l0, -, sd, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_facts ⟨sd, l0⟩).2.2.2
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
      exact ⟨.of_forall fun _ => l0, .inl ((varies_trinomial (a * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (b := b * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (c := c * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (.inr (mul_ne_zero c0 (mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)))) t).congr_near (.of_forall fun v => by ring))⟩
    · try rw [show (PowerExt.complexWith E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
      obtain ⟨c0, l0, -, sd, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_facts ⟨sd, l0⟩).2.2.2
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
      refine ⟨.of_forall fun _ => ⟨sd, D0⟩, varies_linear_or_one (α := 2 * c * d * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) (β := 2 * c * e * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) (fun v => by ring) fun z => ?_⟩
      have e0 : e = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_right (inv_ne_zero D0))).resolve_left (mul_ne_zero two_ne_zero c0)
      subst e0
      have d0 : d ≠ 0 := fun z => D0 (by rw [z]; ring)
      rw [show 2 * c * d + -1 * b * 0 + -1 * 0 * s = 2 * c * d by ring]
      field_simp
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [rule80_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := NearLaws.complexWith E
  try rw [show (PowerExt.complexWith E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
  obtain ⟨c0, l0, -, sd, D0⟩ := hc
  have s2 := L.root_sq _ sd
  have s0 : (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_facts ⟨sd, l0⟩).2.2.2
  generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1.1
  have Xd : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined ((a + b * v + c * v ^ 2)) 2 ∧ (a + b * v + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_of_root_ne h.1.2
  have eR : ∀ v, (2 * c * (d + e * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := hF.mono fun v h => by rw [← eR]; exact .inl h.2.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.pow_multiple (f' := fun _ => e) (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)
  have ws : ∀ v, (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := fun v => by ring
  have Wd : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 := hF.mono fun v h => by rw [← ws]; exact root_defined_slit E h.2.1
  obtain ⟨σ, σ0, -, hσ⟩ := L.root_multiple w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((Interp.complex.withExt E).rootDefined (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ ((Interp.complex.withExt E).rootDefined (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ 1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ (Interp.complex.withExt E).root (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 = (Interp.complex.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 * (Interp.complex.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) = ((b + s + 2 * c * v) * (2 * s)⁻¹) * (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) := by
      have : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = -1 * c * (s ^ 2)⁻¹ := by rw [s2]
      rw [this]; field_simp; linear_combination -s2
    rw [e1] at h1 ⊢
    exact O.root_unit_factors h1 (e1 ▸ mul_ne_zero w0 h2.2) (by ring)
  have hs := L.root_near (u := fun v => ((b + s + 2 * c * v) * (2 * s)⁻¹)) (u' := fun _ => (2 * c * (2 * s)⁻¹)) (hU.mono fun v h => ⟨(((((hasStrictDerivAt_id v).const_mul (2 * c)).const_add (b + s)).mul_const (2 * s)⁻¹).congr_deriv (by simp)), h.1⟩)
  refine ⟨2 * s * σ * (c * ρ)⁻¹, fun v => (2 * c * (2 * s)⁻¹) * (2 * (Interp.complex.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_facts ⟨X1, X0⟩).2.2.2
  have rV := (L.root_facts ⟨V1, V0⟩).2.2.2
  have R0 : (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * e * s * (((b + s + 2 * c * v) * (2 * s)⁻¹)) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹ = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    have h8 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero s0)
    linear_combination -h9 + (e * (b + s + 2 * c * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * h8
  obtain ⟨hv1, x1, x2⟩ := h.1
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := by ring
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  refine ⟨⟨⟨⟨sd, sd, mul_ne_zero two_ne_zero s0⟩, U1⟩, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero (mul_ne_zero two_ne_zero s0))) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨sd, P1⟩, l0, HW2⟩, ⟨X1, ⟨sd, D0⟩, hR⟩, mul_ne_zero (mul_ne_zero c0 rX) (mul_ne_zero ρ0 rP)⟩
  · generalize (Interp.complex.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (Interp.complex.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (Interp.complex.withExt E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExt.complexWith E).pow ((d + e * v)) m = rP at *
    field_simp
  · exact ⟨⟨⟨sd, sd, D0⟩, hR⟩, V1, rV⟩
  · generalize (Interp.complex.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (Interp.complex.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (Interp.complex.withExt E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExt.complexWith E).pow ((d + e * v)) m = rP at *
    field_simp
    linear_combination -hUV

theorem listRule91_v2fractional_real : CRule.HoldsFX listRule91.heads listRule91 .real := by
  refine ⟨by simp [Supported, listRule91.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [listRule91] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := NearLaws.realWith E
  obtain ⟨c1, l1, ⟨sd, D0⟩, hi⟩ := hc
  replace c1 : c < 0 := c1
  replace l1 : 0 < b ^ 2 + -1 * 4 * a * c := l1
  have c0 : c ≠ 0 := ne_of_lt c1
  have l0 : b ^ 2 + -1 * 4 * a * c ≠ 0 := ne_of_gt l1
  have s2 := L.root_sq _ sd
  have s0 : (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_facts ⟨sd, l0⟩).2.2.2
  generalize (Interp.real.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1
  have Xd : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined ((a + b * v + c * v ^ 2)) 2 ∧ (a + b * v + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_of_root_ne h.2
  have eR : ∀ v, (2 * c * (d + e * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := Pd.mono fun v h => by
    have hj : (∃ k : ℤ, m = k) → (PowerExt.realWith E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := fun ⟨k, hk⟩ => by rw [hk]; exact L.pow.int_defined _ k (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (L.pow.ne_zero _ _ h))
    rcases hi with hi | hi
    · exact hj hi
    · rcases h with h | h
      · exact .inl (mul_pos (mul_pos_of_neg_of_neg (by linarith) (inv_lt_zero.2 (show _ < _ from hi.2))) h)
      · exact hj h.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.pow_multiple (f' := fun _ => e) (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)
  have ws : ∀ v, (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := fun v => by ring
  have Wd : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 := Xd.mono fun v h => ⟨by simp [intValue?_eq], (mul_pos (mul_pos (by linarith) (inv_pos.2 l1)) (root_pos h.1 h.2)).le⟩
  obtain ⟨σ, σ0, -, hσ⟩ := L.root_multiple w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((Interp.real.withExt E).rootDefined (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ ((Interp.real.withExt E).rootDefined (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ 1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ (Interp.real.withExt E).root (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 = (Interp.real.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 * (Interp.real.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) = ((b + s + 2 * c * v) * (2 * s)⁻¹) * (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) := by
      have : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = -1 * c * (s ^ 2)⁻¹ := by rw [s2]
      rw [this]; field_simp; linear_combination -s2
    rw [e1] at h1 ⊢
    exact O.root_unit_factors h1 (e1 ▸ mul_ne_zero w0 h2.2) (by ring)
  have hs := L.root_near (u := fun v => ((b + s + 2 * c * v) * (2 * s)⁻¹)) (u' := fun _ => (2 * c * (2 * s)⁻¹)) (hU.mono fun v h => ⟨(((((hasStrictDerivAt_id v).const_mul (2 * c)).const_add (b + s)).mul_const (2 * s)⁻¹).congr_deriv (by simp)), h.1⟩)
  refine ⟨2 * s * σ * (c * ρ)⁻¹, fun v => (2 * c * (2 * s)⁻¹) * (2 * (Interp.real.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_facts ⟨X1, X0⟩).2.2.2
  have rV := (L.root_facts ⟨V1, V0⟩).2.2.2
  have R0 : (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * e * s * (((b + s + 2 * c * v) * (2 * s)⁻¹)) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹ = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    have h8 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero s0)
    linear_combination -h9 + (e * (b + s + 2 * c * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * h8
  obtain ⟨hv1, x1, x2⟩ := h
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := by ring
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  refine ⟨⟨⟨⟨sd, sd, mul_ne_zero two_ne_zero s0⟩, U1⟩, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero (mul_ne_zero two_ne_zero s0))) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨sd, P1⟩, l0, HW2⟩, ⟨X1, ⟨sd, D0⟩, hR⟩, mul_ne_zero (mul_ne_zero c0 rX) (mul_ne_zero ρ0 rP)⟩
  · generalize (Interp.real.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (Interp.real.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (Interp.real.withExt E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExt.realWith E).pow ((d + e * v)) m = rP at *
    field_simp
  · exact ⟨⟨⟨sd, sd, D0⟩, hR⟩, V1, rV⟩
  · generalize (Interp.real.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (Interp.real.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (Interp.real.withExt E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExt.realWith E).pow ((d + e * v)) m = rP at *
    field_simp
    linear_combination -hUV

theorem listRule91_off_cut_v2fractional_complex : CRule.HoldsFX listRule91_off_cut.heads listRule91_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule91_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [listRule91_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals have O := NearLaws.complexWith E
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
    · try rw [show (PowerExt.complexWith E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
      obtain ⟨c0, l0, -, sd, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_facts ⟨sd, l0⟩).2.2.2
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
      exact ⟨.of_forall fun _ => l0, .inl ((varies_trinomial (a * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (b := b * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (c := c * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (.inr (mul_ne_zero c0 (mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)))) t).congr_near (.of_forall fun v => by ring))⟩
    · try rw [show (PowerExt.complexWith E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
      obtain ⟨c0, l0, -, sd, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_facts ⟨sd, l0⟩).2.2.2
      generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
      refine ⟨.of_forall fun _ => ⟨sd, D0⟩, varies_linear_or_one (α := 2 * c * d * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) (β := 2 * c * e * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) (fun v => by ring) fun z => ?_⟩
      have e0 : e = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_right (inv_ne_zero D0))).resolve_left (mul_ne_zero two_ne_zero c0)
      subst e0
      have d0 : d ≠ 0 := fun z => D0 (by rw [z]; ring)
      rw [show 2 * c * d + -1 * b * 0 + -1 * 0 * s = 2 * c * d by ring]
      field_simp
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [listRule91_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := NearLaws.complexWith E
  try rw [show (PowerExt.complexWith E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
  obtain ⟨c0, l0, -, sd, D0⟩ := hc
  have s2 := L.root_sq _ sd
  have s0 : (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_facts ⟨sd, l0⟩).2.2.2
  generalize (Interp.complex.withExt E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1.1
  have Xd : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined ((a + b * v + c * v ^ 2)) 2 ∧ (a + b * v + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_of_root_ne h.1.2
  have eR : ∀ v, (2 * c * (d + e * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := hF.mono fun v h => by rw [← eR]; exact .inl h.2.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.pow_multiple (f' := fun _ => e) (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)
  have ws : ∀ v, (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := fun v => by ring
  have Wd : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 := hF.mono fun v h => by rw [← ws]; exact root_defined_slit E h.2.1
  obtain ⟨σ, σ0, -, hσ⟩ := L.root_multiple w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((Interp.complex.withExt E).rootDefined (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ ((Interp.complex.withExt E).rootDefined (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ 1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ (Interp.complex.withExt E).root (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 = (Interp.complex.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 * (Interp.complex.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) = ((b + s + 2 * c * v) * (2 * s)⁻¹) * (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) := by
      have : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = -1 * c * (s ^ 2)⁻¹ := by rw [s2]
      rw [this]; field_simp; linear_combination -s2
    rw [e1] at h1 ⊢
    exact O.root_unit_factors h1 (e1 ▸ mul_ne_zero w0 h2.2) (by ring)
  have hs := L.root_near (u := fun v => ((b + s + 2 * c * v) * (2 * s)⁻¹)) (u' := fun _ => (2 * c * (2 * s)⁻¹)) (hU.mono fun v h => ⟨(((((hasStrictDerivAt_id v).const_mul (2 * c)).const_add (b + s)).mul_const (2 * s)⁻¹).congr_deriv (by simp)), h.1⟩)
  refine ⟨2 * s * σ * (c * ρ)⁻¹, fun v => (2 * c * (2 * s)⁻¹) * (2 * (Interp.complex.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_facts ⟨X1, X0⟩).2.2.2
  have rV := (L.root_facts ⟨V1, V0⟩).2.2.2
  have R0 : (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * e * s * (((b + s + 2 * c * v) * (2 * s)⁻¹)) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹ = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    have h8 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero s0)
    linear_combination -h9 + (e * (b + s + 2 * c * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * h8
  obtain ⟨hv1, x1, x2⟩ := h.1
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := by ring
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  refine ⟨⟨⟨⟨sd, sd, mul_ne_zero two_ne_zero s0⟩, U1⟩, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero (mul_ne_zero two_ne_zero s0))) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨sd, P1⟩, l0, HW2⟩, ⟨X1, ⟨sd, D0⟩, hR⟩, mul_ne_zero (mul_ne_zero c0 rX) (mul_ne_zero ρ0 rP)⟩
  · generalize (Interp.complex.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (Interp.complex.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (Interp.complex.withExt E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExt.complexWith E).pow ((d + e * v)) m = rP at *
    field_simp
  · exact ⟨⟨⟨sd, sd, D0⟩, hR⟩, V1, rV⟩
  · generalize (Interp.complex.withExt E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (Interp.complex.withExt E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (Interp.complex.withExt E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExt.complexWith E).pow ((d + e * v)) m = rP at *
    field_simp
    linear_combination -hUV

theorem listRule92_v2fractional_real : CRule.HoldsFX listRule92.heads listRule92 .real := by
  refine ⟨by simp [Supported, listRule92.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [listRule92] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := NearLaws.realWith E
  obtain ⟨a1, c1, ⟨⟨-, sd⟩, D0⟩, hi⟩ := hc
  replace a1 : 0 < a := a1
  replace c1 : c < 0 := c1
  have a0 := ne_of_gt a1
  have c0 := ne_of_lt c1
  have s2 := L.root_sq _ sd
  have s0 : (Interp.real.withExt E).root (-1 * c * a⁻¹) 2 ≠ 0 := (L.root_facts ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero a0)⟩).2.2.2
  generalize (Interp.real.withExt E).root (-1 * c * a⁻¹) 2 = s at *
  have s3 : a * s ^ 2 = -c := by rw [s2]; field_simp
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1
  have Xd : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined ((a + c * v ^ 2)) 2 ∧ (a + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_of_root_ne h.2
  have eR : ∀ v, (c * (d + e * v) * (c * d + -1 * a * e * s)⁻¹) = (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined ((c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v)) m := Pd.mono fun v h => by
    have hj : (∃ k : ℤ, m = k) → (PowerExt.realWith E).powDefined ((c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v)) m := fun ⟨k, hk⟩ => by rw [hk]; exact L.pow.int_defined _ k (mul_ne_zero (mul_ne_zero c0 (inv_ne_zero D0)) (L.pow.ne_zero _ _ h))
    rcases hi with hi | hi
    · exact hj hi
    · rcases h with h | h
      · exact .inl (mul_pos (mul_pos_of_neg_of_neg c1 (inv_lt_zero.2 (show _ < _ from hi.2))) h)
      · exact hj h.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.pow_multiple (f' := fun _ => e) (mul_ne_zero c0 (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : a⁻¹ ≠ 0 := inv_ne_zero a0
  have ws : ∀ v, (1 + c * v ^ 2 * a⁻¹) = a⁻¹ * (a + c * v ^ 2) := fun v => by field_simp
  have Wd : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (a⁻¹ * (a + c * v ^ 2)) 2 := Xd.mono fun v h => ⟨by simp [intValue?_eq], (mul_pos (inv_pos.2 a1) (root_pos h.1 h.2)).le⟩
  obtain ⟨σ, σ0, -, hσ⟩ := L.root_multiple w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((Interp.real.withExt E).rootDefined (((1 + -1 * s * v) * 2⁻¹)) 2 ∧ ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ ((Interp.real.withExt E).rootDefined (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 ∧ 1 + -1 * ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ (Interp.real.withExt E).root (a⁻¹ * (a + c * v ^ 2)) 2 = 2 * ((Interp.real.withExt E).root (((1 + -1 * s * v) * 2⁻¹)) 2 * (Interp.real.withExt E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2) := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : a⁻¹ * (a + c * v ^ 2) = 4 * (((1 + -1 * s * v) * 2⁻¹) * (1 + -1 * ((1 + -1 * s * v) * 2⁻¹))) := by
      field_simp; linear_combination (4 * v ^ 2) * s3
    rw [e1] at h1 ⊢
    have := O.root_scaled_factors (by simpa using O.lt_nat 4 (by norm_num)) h1 (fun z => mul_ne_zero w0 h2.2 (by rw [e1, z, mul_zero])) (by ring)
    rwa [O.root_four] at this
  have hs := L.root_near (u := fun v => ((1 + -1 * s * v) * 2⁻¹)) (u' := fun _ => (-1 * s * 2⁻¹)) (hU.mono fun v h => ⟨((((hasStrictDerivAt_id v).const_mul (-1 * s)).const_add 1).mul_const 2⁻¹).congr_deriv (by simp), h.1⟩)
  refine ⟨2 * a * s * σ * (c * ρ)⁻¹, fun v => (-1 * s * 2⁻¹) * (2 * (Interp.real.withExt E).root (((1 + -1 * s * v) * 2⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_facts ⟨X1, X0⟩).2.2.2
  have rV := (L.root_facts ⟨V1, V0⟩).2.2.2
  have R0 : (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero c0 (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * a * e * s * (((1 + -1 * s * v) * 2⁻¹)) * (c * d + -1 * a * e * s)⁻¹ = (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    linear_combination -h9 - e * v * (c * d + -1 * a * e * s)⁻¹ * s3
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (1 + c * v ^ 2 * a⁻¹) = a⁻¹ * (a + c * v ^ 2) := by field_simp
  have h := h
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  have n1 := mul_ne_zero ρ0 rP
  refine ⟨⟨?_, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s0) (inv_ne_zero two_ne_zero)) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [a0, sd, U1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · simp only [a0, c0, sd, D0, HW2, h.1, X1, hR, rX, n1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (Interp.real.withExt E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (Interp.real.withExt E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (Interp.real.withExt E).root ((a + c * v ^ 2)) 2 = gX at *
    generalize (PowerExt.realWith E).pow ((d + e * v)) m = gP at *
    field_simp
  · simp only [a0, sd, D0, hR, V1, rV, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (Interp.real.withExt E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (Interp.real.withExt E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (Interp.real.withExt E).root ((a + c * v ^ 2)) 2 = gX at *
    generalize (PowerExt.realWith E).pow ((d + e * v)) m = gP at *
    field_simp
    linear_combination -c * hUV + σ * gX * s3

theorem listRule92_off_cut_v2fractional_complex : CRule.HoldsFX listRule92_off_cut.heads listRule92_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule92_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [listRule92_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals have O := NearLaws.complexWith E
    all_goals generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
    · obtain ⟨a0, c0, -, ⟨-, sd⟩, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (Interp.complex.withExt E).root (-1 * c * a⁻¹) 2 ≠ 0 := (L.root_facts ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero a0)⟩).2.2.2
      generalize (Interp.complex.withExt E).root (-1 * c * a⁻¹) 2 = s at *
      have s3 : a * s ^ 2 = -c := by rw [s2]; field_simp
      exact ⟨.of_forall fun _ => a0, .inl ((varies_trinomial 1 (b := 0) (c := c * a⁻¹) (.inr (mul_ne_zero c0 (inv_ne_zero a0))) t).congr_near (.of_forall fun v => by ring))⟩
    · obtain ⟨a0, c0, -, ⟨-, sd⟩, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (Interp.complex.withExt E).root (-1 * c * a⁻¹) 2 ≠ 0 := (L.root_facts ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero a0)⟩).2.2.2
      generalize (Interp.complex.withExt E).root (-1 * c * a⁻¹) 2 = s at *
      have s3 : a * s ^ 2 = -c := by rw [s2]; field_simp
      refine ⟨.of_forall fun _ => ?_, varies_linear_or_one (α := c * d * (c * d + -1 * a * e * s)⁻¹) (β := c * e * (c * d + -1 * a * e * s)⁻¹) (fun v => by ring) fun z => ?_⟩
      · simp only [a0, sd, D0, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
      have e0 : e = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_right (inv_ne_zero D0))).resolve_left c0
      subst e0
      have d0 : d ≠ 0 := fun z => D0 (by rw [z]; ring)
      rw [show c * d + -1 * a * 0 * s = c * d by ring]
      field_simp
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [listRule92_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := NearLaws.complexWith E
  obtain ⟨a0, c0, -, ⟨-, sd⟩, D0⟩ := hc
  have s2 := L.root_sq _ sd
  have s0 : (Interp.complex.withExt E).root (-1 * c * a⁻¹) 2 ≠ 0 := (L.root_facts ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero a0)⟩).2.2.2
  generalize (Interp.complex.withExt E).root (-1 * c * a⁻¹) 2 = s at *
  have s3 : a * s ^ 2 = -c := by rw [s2]; field_simp
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1.1
  have Xd : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined ((a + c * v ^ 2)) 2 ∧ (a + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_of_root_ne h.1.2
  have eR : ∀ v, (c * (d + e * v) * (c * d + -1 * a * e * s)⁻¹) = (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined ((c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v)) m := hF.mono fun v h => by rw [← eR]; exact .inl h.2.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.pow_multiple (f' := fun _ => e) (mul_ne_zero c0 (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : a⁻¹ ≠ 0 := inv_ne_zero a0
  have ws : ∀ v, (1 + c * v ^ 2 * a⁻¹) = a⁻¹ * (a + c * v ^ 2) := fun v => by field_simp
  have Wd : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined (a⁻¹ * (a + c * v ^ 2)) 2 := hF.mono fun v h => by rw [← ws]; exact root_defined_slit E h.2.1
  obtain ⟨σ, σ0, -, hσ⟩ := L.root_multiple w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((Interp.complex.withExt E).rootDefined (((1 + -1 * s * v) * 2⁻¹)) 2 ∧ ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ ((Interp.complex.withExt E).rootDefined (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 ∧ 1 + -1 * ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ (Interp.complex.withExt E).root (a⁻¹ * (a + c * v ^ 2)) 2 = 2 * ((Interp.complex.withExt E).root (((1 + -1 * s * v) * 2⁻¹)) 2 * (Interp.complex.withExt E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2) := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : a⁻¹ * (a + c * v ^ 2) = 4 * (((1 + -1 * s * v) * 2⁻¹) * (1 + -1 * ((1 + -1 * s * v) * 2⁻¹))) := by
      field_simp; linear_combination (4 * v ^ 2) * s3
    rw [e1] at h1 ⊢
    have := O.root_scaled_factors (by simpa using O.lt_nat 4 (by norm_num)) h1 (fun z => mul_ne_zero w0 h2.2 (by rw [e1, z, mul_zero])) (by ring)
    rwa [O.root_four] at this
  have hs := L.root_near (u := fun v => ((1 + -1 * s * v) * 2⁻¹)) (u' := fun _ => (-1 * s * 2⁻¹)) (hU.mono fun v h => ⟨((((hasStrictDerivAt_id v).const_mul (-1 * s)).const_add 1).mul_const 2⁻¹).congr_deriv (by simp), h.1⟩)
  refine ⟨2 * a * s * σ * (c * ρ)⁻¹, fun v => (-1 * s * 2⁻¹) * (2 * (Interp.complex.withExt E).root (((1 + -1 * s * v) * 2⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_facts ⟨X1, X0⟩).2.2.2
  have rV := (L.root_facts ⟨V1, V0⟩).2.2.2
  have R0 : (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero c0 (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * a * e * s * (((1 + -1 * s * v) * 2⁻¹)) * (c * d + -1 * a * e * s)⁻¹ = (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    linear_combination -h9 - e * v * (c * d + -1 * a * e * s)⁻¹ * s3
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (1 + c * v ^ 2 * a⁻¹) = a⁻¹ * (a + c * v ^ 2) := by field_simp
  have h := h.1
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  have n1 := mul_ne_zero ρ0 rP
  refine ⟨⟨?_, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s0) (inv_ne_zero two_ne_zero)) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [a0, sd, U1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · simp only [a0, c0, sd, D0, HW2, h.1, X1, hR, rX, n1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (Interp.complex.withExt E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (Interp.complex.withExt E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (Interp.complex.withExt E).root ((a + c * v ^ 2)) 2 = gX at *
    generalize (PowerExt.complexWith E).pow ((d + e * v)) m = gP at *
    field_simp
  · simp only [a0, sd, D0, hR, V1, rV, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (Interp.complex.withExt E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (Interp.complex.withExt E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (Interp.complex.withExt E).root ((a + c * v ^ 2)) 2 = gX at *
    generalize (PowerExt.complexWith E).pow ((d + e * v)) m = gP at *
    field_simp
    linear_combination -c * hUV + σ * gX * s3

theorem rule78_positive_v2fractional_real : CRule.HoldsFX rule78_positive.heads rule78_positive .real := by
  refine holdsFX_subst_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule78_positive.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.realWith E
    intro env hc _
    have hc := L.conds hc
    simp only [definedF_cutAway_real, List.mem_singleton, forall_eq]
    simp only [(L.read _ _).2, (L.read _ _).1]
    simp only [rule78_positive] at hc ⊢
    read_rule at hc ⊢
    try rw [show (PowerExt.realWith E).pow (env "b") 2 = env "b" ^ 2 by simpa using L.pow.pow_int (env "b") 2] at hc
    generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at hc ⊢
    obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ 0 < a + b * s + c * s ^ 2 := positive_somewhere hc.1 hc.2
    refine ⟨s, ?_⟩
    have k : ContinuousAt (fun v : ℝ => a + b * v + c * v ^ 2) s := by fun_prop
    filter_upwards [k.eventually_const_lt hs, eventually_gt_nhds s0] with v h1 h2
    exact ⟨⟨.inl h2, ⟨by simp [intValue?_eq], h1.le⟩, (Real.sqrt_pos.2 h1).ne'⟩, h2⟩
  refine (Laws.realWith E).subst_local (F := rule78_positive.body) (fun ρ => 0 < ρ "x") (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc t hF => ?_
  · obtain ⟨h1, h2⟩ := (definedF_cutAway_real _ _).1 h
    exact ⟨((Laws.realWith E).read _ _).2.1 h1, (h2 _ (List.mem_singleton.2 rfl)).2⟩
  · rw [evalF_cutAway, ((Laws.realWith E).read _ _).1]
  have L := Laws.realWith E
  simp only [rule78_positive] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at hF ⊢
  have Z := PowersOfRoots.realWith E
  have hv : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => v) 1 v ∧ (Interp.real.withExt E).rootDefined v 2 ∧ v ≠ 0 :=
    hF.mono fun v h => ⟨hasStrictDerivAt_id v, ⟨⟨by simp [intValue?_eq], h.2.le⟩, h.2.ne'⟩⟩
  have hs := L.root_near hv
  refine ⟨2, fun v => 1 * (2 * (Interp.real.withExt E).root v 2)⁻¹, ?_⟩
  filter_upwards [hF, hv, hs] with v h hv ⟨r0, r2, dy⟩
  have r4 : (Interp.real.withExt E).root v 2 ^ 4 = v ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, r2]
  obtain ⟨-, vd, v0⟩ := hv
  have hm : (PowerExt.realWith E).pow ((Interp.real.withExt E).root v 2) (2 * m + 1) = (PowerExt.realWith E).pow v m * (Interp.real.withExt E).root v 2 := by
    have h1 := (L.alg.add ((Interp.real.withExt E).root v 2) (2 * m) 1 (Z.defined _ _ vd v0) (Z.defined _ _ vd v0)).2
    have h2 : (PowerExt.realWith E).pow ((Interp.real.withExt E).root v 2) 1 = (Interp.real.withExt E).root v 2 := by simpa using L.pow.pow_int ((Interp.real.withExt E).root v 2) 1
    rw [h1, h2, Z.pow _ _ vd v0]
  rw [r2, r4, hm]
  refine ⟨⟨vd, dy, by simp [r0]⟩, rfl, ⟨.inr (Z.defined _ _ vd v0), h.1.2⟩, ?_⟩
  have x0 := h.1.2.2
  field_simp

theorem rule78_off_cut_v2fractional_complex : CRule.HoldsFX rule78_off_cut.heads rule78_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule78_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨.of_forall fun _ => trivial, .inl (Varies.var t)⟩
  refine (Laws.complexWith E).subst_local (fun ρ => ρ "x" ∈ Complex.slitPlane) (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [rule78_off_cut] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at hF ⊢
  have Z := PowersOfRoots.complexWith E
  have hv : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => v) 1 v ∧ (Interp.complex.withExt E).rootDefined v 2 ∧ v ≠ 0 :=
    hF.mono fun v h => ⟨hasStrictDerivAt_id v, ⟨root_defined_slit E h.2, Complex.slitPlane_ne_zero h.2⟩⟩
  have hs := L.root_near hv
  refine ⟨2, fun v => 1 * (2 * (Interp.complex.withExt E).root v 2)⁻¹, ?_⟩
  filter_upwards [hF, hv, hs] with v h hv ⟨r0, r2, dy⟩
  have r4 : (Interp.complex.withExt E).root v 2 ^ 4 = v ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, r2]
  obtain ⟨-, vd, v0⟩ := hv
  have hm : (PowerExt.complexWith E).pow ((Interp.complex.withExt E).root v 2) (2 * m + 1) = (PowerExt.complexWith E).pow v m * (Interp.complex.withExt E).root v 2 := by
    have h1 := (L.alg.add ((Interp.complex.withExt E).root v 2) (2 * m) 1 (Z.defined _ _ vd v0) (Z.defined _ _ vd v0)).2
    have h2 : (PowerExt.complexWith E).pow ((Interp.complex.withExt E).root v 2) 1 = (Interp.complex.withExt E).root v 2 := by simpa using L.pow.pow_int ((Interp.complex.withExt E).root v 2) 1
    rw [h1, h2, Z.pow _ _ vd v0]
  rw [r2, r4, hm]
  refine ⟨⟨vd, dy, by simp [r0]⟩, rfl, ⟨.inr (Z.defined _ _ vd v0), h.1.2⟩, ?_⟩
  have x0 := h.1.2.2
  field_simp

end OSR.Rubi.S1_2_1_2
