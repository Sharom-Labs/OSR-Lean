module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.AbsoluteRatios
public import OSR.Rubi.C4.S4_7_7.ProofsHalfAngles
public import OSR.Rubi.C4.S4_7_7.StatedHalfAnglePowers
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.7: powers of f + g sin(d + e x) and f + g cos(d + e x) as powers of a half angle -/

namespace OSR.Rubi.S4_7_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem half_angle_sine {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hneg : ∀ u, I.cos (-u) = I.cos u ∧ I.sin (-u) = -I.sin u)
    (hk : ∃ k : 𝕜, 2 * k ^ 2 = 1 ∧ I.cos (I.pi * 4⁻¹) = k ∧ I.sin (I.pi * 4⁻¹) = k) {f g : 𝕜} (d e x : 𝕜)
    (h1 : f ^ 2 + -1 * g ^ 2 = 0) (g0 : g ≠ 0) :
    f + g * I.sin (d + e * x) = 2 * f * I.cos (d * 2⁻¹ + -1 * f * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹) ^ 2 ∧
      g * I.cos (d + e * x) = -(2 * f * I.sin (d * 2⁻¹ + -1 * f * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹) *
        I.cos (d * 2⁻¹ + -1 * f * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹)) := by
  obtain ⟨k, k1, k2, k3⟩ := hk
  have q := L.fn.sq ((d + e * x) * 2⁻¹)
  have s2 := L.fn.sin_two ((d + e * x) * 2⁻¹)
  have c2 := L.fn.cos_add ((d + e * x) * 2⁻¹) ((d + e * x) * 2⁻¹)
  rw [show 2 * ((d + e * x) * 2⁻¹) = d + e * x by ring] at s2
  rw [show (d + e * x) * 2⁻¹ + (d + e * x) * 2⁻¹ = d + e * x by ring] at c2
  have f0 : f ≠ 0 := by
    rintro rfl
    exact g0 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linear_combination -h1))
  rcases mul_eq_zero.1 (show (f - g) * (f + g) = 0 by linear_combination h1) with h | h
  · obtain rfl : f = g := by linear_combination h
    rw [show d * 2⁻¹ + -1 * f * I.pi * (4 * f)⁻¹ + e * x * 2⁻¹ = (d + e * x) * 2⁻¹ + -(I.pi * 4⁻¹) by field_simp; ring,
      s2, c2, L.fn.cos_add, L.fn.sin_add, (hneg _).1, (hneg _).2, k2, k3]
    generalize I.sin ((d + e * x) * 2⁻¹) = S at *
    generalize I.cos ((d + e * x) * 2⁻¹) = C at *
    exact ⟨by linear_combination -f * (S + C) ^ 2 * k1 - f * q, by linear_combination f * (S ^ 2 - C ^ 2) * k1⟩
  · obtain rfl : f = -g := by linear_combination h
    rw [show d * 2⁻¹ + -1 * -g * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹ = (d + e * x) * 2⁻¹ + I.pi * 4⁻¹ by field_simp; ring,
      s2, c2, L.fn.cos_add, L.fn.sin_add, k2, k3]
    generalize I.sin ((d + e * x) * 2⁻¹) = S at *
    generalize I.cos ((d + e * x) * 2⁻¹) = C at *
    exact ⟨by linear_combination g * (C - S) ^ 2 * k1 + g * q, by linear_combination -g * (C ^ 2 - S ^ 2) * k1⟩

theorem half_angle_cosine {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (d e x : 𝕜) :
    I.cos (d + e * x) = 2 * I.cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 - 1 ∧
      I.cos (d + e * x) = 1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 ∧
      I.sin (d + e * x) = 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) * I.cos (d * 2⁻¹ + e * x * 2⁻¹) := by
  have q := L.fn.sq (d * 2⁻¹ + e * x * 2⁻¹)
  have s2 := L.fn.sin_two (d * 2⁻¹ + e * x * 2⁻¹)
  have c2 := L.fn.cos_add (d * 2⁻¹ + e * x * 2⁻¹) (d * 2⁻¹ + e * x * 2⁻¹)
  rw [show 2 * (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at s2
  rw [show d * 2⁻¹ + e * x * 2⁻¹ + (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at c2
  exact ⟨by linear_combination c2 - q, by linear_combination c2 + q, by linear_combination s2⟩

theorem rule30_real_form_v2fractional_real : CRule.HoldsFX rule30_real_form.heads rule30_real_form .real := by
  refine ⟨by simp [Supported, rule30_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule30_real_form] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff]
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  refine ⟨(2 * f) ^ n, .of_forall fun x hF => ?_⟩
  obtain ⟨hF1, hB⟩ := hF
  obtain ⟨h1, g0⟩ := hc
  obtain ⟨key, key'⟩ := half_angle_sine L quarter_real.1 quarter_real.2 d e x h1 g0
  rw [key] at hB ⊢
  obtain ⟨w0, hp⟩ := scaled_square_power hB
  have hW := (Real.rpow_pos_of_pos (abs_pos.2 w0) (2 * n)).ne'
  have hd := abs_pos.2 w0
  have Q0 : ¬4 * g = 0 := mul_ne_zero (by norm_num) g0
  rw [hp]
  refine ⟨by first | exact ⟨hF1, .inl hd⟩ | exact ⟨hF1, Q0, .inl hd⟩, by first | exact ⟨hB, .inl hd, hW⟩ | exact ⟨hB, ⟨Q0, .inl hd⟩, hW⟩ | exact ⟨hB, Q0, .inl hd⟩ | exact ⟨hB, ⟨hW, .inl hd⟩⟩ | exact ⟨hB, ⟨Q0, hW⟩, Q0, .inl hd⟩ | exact ⟨hB, hW, Q0, .inl hd⟩ | tauto, ?_, ?_⟩
  · exact mul_inv_cancel_right₀ hW _
  · ring

theorem rule30_offCut_holdsF {F' : Expr} (E : Ext ℂ)
    (hB : Bases (Interp.complex.withExt E) (PowerExt.complexWith E) rule30_offCut.conditions rule30_offCut.body F'
      [((.app1 .cos (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.const .pi)) (.pow (.app2 .mul (.int 4) (.var "g")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))), (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule30_offCut.conditions F' rule30_offCut.result rule30_offCut.integrals := by
  have L := Laws.complexWith E
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule30_offCut] at hc hF hz ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hF1, hB'⟩ := hF
  obtain ⟨h1, g0, e0⟩ := hc
  obtain ⟨key, key'⟩ := half_angle_sine L quarter_complex.1 quarter_complex.2 d e x h1 g0
  have y0 := L.pow.ne_zero _ _ hB'
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.alg.ne_zero _ _ hz
  have f0 : f ≠ 0 := by
    intro h
    rw [key, h] at y0
    exact y0 (by ring)
  have cn : ∀ X Y Z : ℂ, Y ≠ 0 → X * Y⁻¹ * (Z * Y) = X * Z := fun X Y Z h => by field_simp
  have q0 : ¬4 * g = 0 := mul_ne_zero (by norm_num) g0
  constructorm* _ ∧ _
  all_goals first | exact hF1 | exact q0 | exact hz | exact hB' | exact y0 | exact w0 | exact (cn _ _ _ W0).trans (mul_comm _ _) | skip
  rw [key, show g * ((Interp.complex.withExt E).cos (d + e * x) * e) = g * (Interp.complex.withExt E).cos (d + e * x) * e by ring, key']
  field_simp
  try ring

theorem rule30_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule30_offCut.conditions rule30_offCut.body rule30_offCut.offCutComplex := by
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have e0 := ne_of_condF hcs "e" (by simp [rule30_offCut])
  have g0 := ne_of_condF hcs "g" (by simp [rule30_offCut])
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF, g0],
    (varies_cosine (E := E) (t := t) (a := env "d" * 2⁻¹ + -1 * env "f" * (Interp.complex.withExt E).pi * (4 * env "g")⁻¹)
      (b := env "e" * 2⁻¹) (mul_ne_zero e0 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [evalF]
        simp only [(Laws.complexWith E).pow.pow_neg_one]
        congr 1
        ring⟩

theorem rule30_offCut_v2fractional_complex : CRule.HoldsFX rule30_offCut.heads rule30_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule30_offCut.heads]) rule30_offCut_cut (.inl rfl)
    fun E => rule30_offCut_holdsF E (bases_complex E _ _ _ _ _ (by simp [rule30_offCut]))

theorem rule31_real_form_v2fractional_real : CRule.HoldsFX rule31_real_form.heads rule31_real_form .real := by
  refine ⟨by simp [Supported, rule31_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule31_real_form] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff]
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  refine ⟨(2 * f) ^ n, .of_forall fun x hF => ?_⟩
  obtain ⟨hF1, hB⟩ := hF
  obtain ⟨c1, c2, s2⟩ := half_angle_cosine L d e x
  have key : f + g * (Interp.real.withExt E).cos (d + e * x) = 2 * f * (Interp.real.withExt E).cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by rw [c1]; linear_combination (1 - 2 * (Interp.real.withExt E).cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hc
  rw [key] at hB ⊢
  obtain ⟨w0, hp⟩ := scaled_square_power hB
  have hW := (Real.rpow_pos_of_pos (abs_pos.2 w0) (2 * n)).ne'
  have hd := abs_pos.2 w0
  skip
  rw [hp]
  refine ⟨by first | exact ⟨hF1, .inl hd⟩ | exact ⟨hF1, Q0, .inl hd⟩, by first | exact ⟨hB, .inl hd, hW⟩ | exact ⟨hB, ⟨Q0, .inl hd⟩, hW⟩ | exact ⟨hB, Q0, .inl hd⟩ | exact ⟨hB, ⟨hW, .inl hd⟩⟩ | exact ⟨hB, ⟨Q0, hW⟩, Q0, .inl hd⟩ | exact ⟨hB, hW, Q0, .inl hd⟩ | tauto, ?_, ?_⟩
  · exact mul_inv_cancel_right₀ hW _
  · ring

theorem rule31_offCut_holdsF {F' : Expr} (E : Ext ℂ)
    (hB : Bases (Interp.complex.withExt E) (PowerExt.complexWith E) rule31_offCut.conditions rule31_offCut.body F'
      [((.app1 .cos (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))), (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule31_offCut.conditions F' rule31_offCut.result rule31_offCut.integrals := by
  have L := Laws.complexWith E
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule31_offCut] at hc hF hz ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hF1, hB'⟩ := hF
  obtain ⟨c1, c2, s2⟩ := half_angle_cosine L d e x
  obtain ⟨h1, e0⟩ := hc
  have key : f + g * (Interp.complex.withExt E).cos (d + e * x) = 2 * f * (Interp.complex.withExt E).cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by rw [c1]; linear_combination (1 - 2 * (Interp.complex.withExt E).cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * h1
  have y0 := L.pow.ne_zero _ _ hB'
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.alg.ne_zero _ _ hz
  have f0 : f ≠ 0 := by
    intro h
    rw [key, h] at y0
    exact y0 (by ring)
  have cn : ∀ X Y Z : ℂ, Y ≠ 0 → X * Y⁻¹ * (Z * Y) = X * Z := fun X Y Z h => by field_simp
  refine ⟨⟨hF1, hz⟩, ⟨⟨y0, hB'⟩, w0, hz⟩, ?_, (cn _ _ _ W0).trans (mul_comm _ _)⟩
  rw [key, s2, show g = f by linear_combination -h1]
  field_simp
  try ring

theorem rule31_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule31_offCut.conditions rule31_offCut.body rule31_offCut.offCutComplex := by
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have e0 := ne_of_condF hcs "e" (by simp [rule31_offCut])
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
    (varies_cosine (E := E) (t := t) (a := env "d" * 2⁻¹)
      (b := env "e" * 2⁻¹) (mul_ne_zero e0 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [evalF]
        simp only [(Laws.complexWith E).pow.pow_neg_one]
        congr 1
        ring⟩

theorem rule31_offCut_v2fractional_complex : CRule.HoldsFX rule31_offCut.heads rule31_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule31_offCut.heads]) rule31_offCut_cut (.inl rfl)
    fun E => rule31_offCut_holdsF E (bases_complex E _ _ _ _ _ (by simp [rule31_offCut]))

theorem rule32_real_form_v2fractional_real : CRule.HoldsFX rule32_real_form.heads rule32_real_form .real := by
  refine ⟨by simp [Supported, rule32_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule32_real_form] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff]
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  refine ⟨(2 * f) ^ n, .of_forall fun x hF => ?_⟩
  obtain ⟨hF1, hB⟩ := hF
  obtain ⟨c1, c2, s2⟩ := half_angle_cosine L d e x
  have key : f + g * (Interp.real.withExt E).cos (d + e * x) = 2 * f * (Interp.real.withExt E).sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by rw [c2]; linear_combination (1 - 2 * (Interp.real.withExt E).sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hc
  rw [key] at hB ⊢
  obtain ⟨w0, hp⟩ := scaled_square_power hB
  have hW := (Real.rpow_pos_of_pos (abs_pos.2 w0) (2 * n)).ne'
  have hd := abs_pos.2 w0
  skip
  rw [hp]
  refine ⟨by first | exact ⟨hF1, .inl hd⟩ | exact ⟨hF1, Q0, .inl hd⟩, by first | exact ⟨hB, .inl hd, hW⟩ | exact ⟨hB, ⟨Q0, .inl hd⟩, hW⟩ | exact ⟨hB, Q0, .inl hd⟩ | exact ⟨hB, ⟨hW, .inl hd⟩⟩ | exact ⟨hB, ⟨Q0, hW⟩, Q0, .inl hd⟩ | exact ⟨hB, hW, Q0, .inl hd⟩ | tauto, ?_, ?_⟩
  · exact mul_inv_cancel_right₀ hW _
  · ring

theorem rule32_offCut_holdsF {F' : Expr} (E : Ext ℂ)
    (hB : Bases (Interp.complex.withExt E) (PowerExt.complexWith E) rule32_offCut.conditions rule32_offCut.body F'
      [((.app1 .sin (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))), (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule32_offCut.conditions F' rule32_offCut.result rule32_offCut.integrals := by
  have L := Laws.complexWith E
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule32_offCut] at hc hF hz ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hF1, hB'⟩ := hF
  obtain ⟨c1, c2, s2⟩ := half_angle_cosine L d e x
  obtain ⟨h1, e0⟩ := hc
  have key : f + g * (Interp.complex.withExt E).cos (d + e * x) = 2 * f * (Interp.complex.withExt E).sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by rw [c2]; linear_combination (1 - 2 * (Interp.complex.withExt E).sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * h1
  have y0 := L.pow.ne_zero _ _ hB'
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.alg.ne_zero _ _ hz
  have f0 : f ≠ 0 := by
    intro h
    rw [key, h] at y0
    exact y0 (by ring)
  have cn : ∀ X Y Z : ℂ, Y ≠ 0 → X * Y⁻¹ * (Z * Y) = X * Z := fun X Y Z h => by field_simp
  refine ⟨⟨hF1, hz⟩, ⟨⟨y0, hB'⟩, w0, hz⟩, ?_, (cn _ _ _ W0).trans (mul_comm _ _)⟩
  rw [key, s2, show g = -f by linear_combination h1]
  field_simp
  try ring

theorem rule32_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule32_offCut.conditions rule32_offCut.body rule32_offCut.offCutComplex := by
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have e0 := ne_of_condF hcs "e" (by simp [rule32_offCut])
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
    (varies_sine (E := E) (t := t) (a := env "d" * 2⁻¹)
      (b := env "e" * 2⁻¹) (mul_ne_zero e0 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [evalF]
        simp only [(Laws.complexWith E).pow.pow_neg_one]
        congr 1
        ring⟩

theorem rule32_offCut_v2fractional_complex : CRule.HoldsFX rule32_offCut.heads rule32_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule32_offCut.heads]) rule32_offCut_cut (.inl rfl)
    fun E => rule32_offCut_holdsF E (bases_complex E _ _ _ _ _ (by simp [rule32_offCut]))

end OSR.Rubi.S4_7_7
