module

public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Toolkit.ArctanhValues
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: square roots of `d + e x²` with `e = -c² d` -/

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem root_factor (V : ArctanhValues I) {c t : 𝕜} (h : I.fnDefined .arctanh (c * t)) : RootOK I (1 + -1 * c ^ 2 * t ^ 2) := by
  rw [show 1 + -1 * c ^ 2 * t ^ 2 = 1 + -(c * t) ^ 2 by ring]
  exact ⟨V.root _ h, V.ne _ h⟩

/-- The factor `√(1 - c² x²)/√(d + e x²)` with `e = -c² d` is locally constant. -/
theorem rule27_source_holdsF (L : Laws I P) (V : ArctanhValues I) :
    AntiderivRecHoldsF I P "x" rule27_source.conditions rule27_source.body rule27_source.result rule27_source.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule27_source] at hc ht ⊢
  read_rule at hc ht ⊢
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hc
  have h1 := root_factor V (by tauto : I.fnDefined .arctanh (env "c" * t))
  have h0 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 ∧ ¬I.root (env "d" + env "e" * t ^ 2) 2 = 0 := by tauto
  have h2 := L.root_ne h1.1 h1.2
  have h3 := h1.1
  refine ⟨fun _ => 0, _, 0, fun v z => (zero_add _).symm, hasDerivAt_const _ _, L.root_ratio_neg h1 ⟨h0.1, L.of_root_ne h0.1 h0.2⟩ he, ?_⟩
  have h4 := h0.2
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (generalize I.root (1 + -1 * env "c" ^ 2 * t ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = r at *
     field_simp
     try ring)

theorem rule27_source_v2fractional_real : rule27_source.HoldsFX rule27_source.heads .real :=
  ⟨by simp [Supported, rule27_source.heads], fun E _ => rule27_source_holdsF (.realWith E) (.realWith E)⟩

theorem rule27_source_v2fractional_complex : rule27_source.HoldsFX rule27_source.heads .complex :=
  ⟨by simp [Supported, rule27_source.heads], fun E _ => rule27_source_holdsF (.complexWith E) (.complexWith E)⟩

/-- The factor `√(1 - c² x²)/√(d + e x²)` with `e = -c² d` is locally constant. -/
theorem rule95_source_holdsF (L : Laws I P) (V : ArctanhValues I) :
    AntiderivRecHoldsF I P "x" rule95_source.conditions rule95_source.body rule95_source.result rule95_source.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule95_source] at hc ht ⊢
  read_rule at hc ht ⊢
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hc
  have h1 := root_factor V (by tauto : I.fnDefined .arctanh (env "c" * t))
  have h0 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 ∧ ¬t * I.root (env "d" + env "e" * t ^ 2) 2 = 0 := by tauto
  have h2 := L.root_ne h1.1 h1.2
  have h3 := h1.1
  have h4 := right_ne_zero_of_mul h0.2
  have t0 := left_ne_zero_of_mul h0.2
  refine ⟨fun _ => 0, _, 0, fun v z => (zero_add _).symm, hasDerivAt_const _ _, L.root_ratio_neg h1 ⟨h0.1, L.of_root_ne h0.1 h4⟩ he, ?_⟩
  have h5 : ¬t * I.root (1 + -1 * env "c" ^ 2 * t ^ 2) 2 = 0 := mul_ne_zero t0 h2
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (generalize I.root (1 + -1 * env "c" ^ 2 * t ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = r at *
     field_simp
     try ring)

theorem rule95_source_v2fractional_real : rule95_source.HoldsFX rule95_source.heads .real :=
  ⟨by simp [Supported, rule95_source.heads], fun E _ => rule95_source_holdsF (.realWith E) (.realWith E)⟩

theorem rule95_source_v2fractional_complex : rule95_source.HoldsFX rule95_source.heads .complex :=
  ⟨by simp [Supported, rule95_source.heads], fun E _ => rule95_source_holdsF (.complexWith E) (.complexWith E)⟩

/-- The derivative of the result of rules 31 and 32, for `W = arctanh(c x)` and `W = arctanh(1/(c x))`. -/
theorem hasDerivAt_over_root (L : Laws I P) {W : 𝕜 → 𝕜} {a b c d e t : 𝕜} (he : e = -(c ^ 2 * d)) (c0 : ¬c = 0)
    (hU : RootOK I (d + e * t ^ 2)) (hW : HasDerivAt W (c * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t) :
    HasDerivAt (fun v => -1 * b * (c * d * I.root (d + e * v ^ 2) 2)⁻¹ + v * (a + b * W v) * (d * I.root (d + e * v ^ 2) 2)⁻¹)
      ((a + b * W t) * (P.pow (d + e * t ^ 2) (3 * 2⁻¹))⁻¹) t := by
  have r0 := L.root_ne hU.1 hU.2
  have r2 := L.root_sq _ hU.1
  have e1 : d + e * t ^ 2 = d * (1 + -1 * c ^ 2 * t ^ 2) := by rw [he]; ring
  have d0 : ¬d = 0 := left_ne_zero_of_mul (e1 ▸ hU.2)
  have hq : HasDerivAt (fun v => d + e * v ^ 2) (e * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul e).const_add d
  have hR := (SlopeAt.of_deriv hq hU.2).root L hU.1
  have h1 := (hR.2.const_mul (c * d)).fun_inv (mul_ne_zero (mul_ne_zero c0 d0) r0)
  have h2 := (hR.2.const_mul d).fun_inv (mul_ne_zero d0 r0)
  have h3 := (h1.const_mul (-1 * b)).fun_add (((hasDerivAt_id' t).fun_mul ((hW.const_mul b).const_add a)).fun_mul h2)
  have eP : P.pow (d + e * t ^ 2) (3 * 2⁻¹) = I.root (d + e * t ^ 2) 2 ^ 3 := by
    have h4 := (L.pow_int_half (m := 3 * 2⁻¹) (j := 1) (by push_cast; norm_num) hU).2.2
    rw [h4, zpow_one]
    linear_combination -(I.root (d + e * t ^ 2) 2) * r2
  refine h3.congr_deriv ?_
  clear h1 h2 h3 hR hW hq
  rw [eP]
  have e2 : (1 + -1 * c ^ 2 * t ^ 2)⁻¹ = d * (d + e * t ^ 2)⁻¹ := by
    rw [e1, mul_inv, mul_inv_cancel_left₀ d0]
  rw [e2]
  beta_reduce
  generalize W t = y at *
  generalize I.root (d + e * t ^ 2) 2 = s at *
  rw [← r2]
  have e3 : d = s ^ 2 - e * t ^ 2 := by rw [r2]; ring
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  field_simp
  linear_combination -((a + b * y) * c) * e3 + b * t * he

theorem three_halves (L : Laws I P) {z : 𝕜} (h : P.powDefined z (3 * 2⁻¹)) : RootOK I z :=
  ⟨L.root_of_half _ _ 2 h (by push_cast; norm_num), L.pow.ne_zero _ _ h⟩

theorem rule31_holdsF (L : Laws I P) (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" rule31.conditions rule31.body rule31.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  simp only [rule31] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he', c0⟩ := hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have key : ∀ᶠ v in 𝓝 t, I.fnDefined .arctanh (env "c" * v) ∧ RootOK I (env "d" + env "e" * v ^ 2) := by
    refine hF.mono fun v hv => ⟨by tauto, three_halves L ?_⟩
    refine hv.2.1.resolve_left fun ⟨n, hn, _⟩ => ?_
    have h0 : ((3 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
      push_cast
      rw [← hn]
      field_simp
    have := Int.cast_injective h0
    omega
  obtain ⟨hA, hU⟩ := key.self_of_nhds
  refine ⟨_, _, hasDerivAt_over_root L he c0 hU (hasDerivAt_arctanh_scale ic hA).2, rfl, key.mono fun v hv => ⟨?_, rfl⟩⟩
  obtain ⟨k1, ⟨k2, k3⟩⟩ := hv
  have d0 : ¬env "d" = 0 := fun h => k3 (by rw [he, h]; ring)
  have k5 := L.root_ne k2 k3
  have k6 := mul_ne_zero (mul_ne_zero c0 d0) k5
  have k7 := mul_ne_zero d0 k5
  tauto

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_holdsF (.realWith E) (InvCalc.realWith E)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_holdsF (.complexWith E) (InvCalc.complexWith E)⟩

theorem rule32_holdsF (L : Laws I P) (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" rule32.conditions rule32.body rule32.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  simp only [rule32] at hc hF ⊢
  read_rule at hc hF ⊢
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hc
  have key : ∀ᶠ v in 𝓝 t, I.fnDefined .arctanh (env "c" * v)⁻¹ ∧ RootOK I (env "d" + env "e" * v ^ 2) ∧ ¬env "c" * v = 0 := by
    refine hF.mono fun v hv => ⟨by tauto, three_halves L ?_, by tauto⟩
    refine hv.2.1.resolve_left fun ⟨n, hn, _⟩ => ?_
    have h0 : ((3 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
      push_cast
      rw [← hn]
      field_simp
    have := Int.cast_injective h0
    omega
  obtain ⟨hA, hU, q0⟩ := key.self_of_nhds
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  refine ⟨_, _, hasDerivAt_over_root L he c0 hU (hasDerivAt_arccoth_scale ic q0 hA).2, rfl, key.mono fun v hv => ⟨?_, rfl⟩⟩
  obtain ⟨k1, ⟨k2, k3⟩, k0⟩ := hv
  have d0 : ¬env "d" = 0 := fun h => k3 (by rw [he, h]; ring)
  have k5 := L.root_ne k2 k3
  have k6 := mul_ne_zero (mul_ne_zero c0 d0) k5
  have k7 := mul_ne_zero d0 k5
  tauto

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_holdsF (.realWith E) (InvCalc.realWith E)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_holdsF (.complexWith E) (InvCalc.complexWith E)⟩

end OSR.Rubi.S7_3_4
