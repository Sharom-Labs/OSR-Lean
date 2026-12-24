module

public import OSR.Rubi.C4.S4_3_12.StatedLogarithms
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiFactor
public import OSR.Toolkit.LocallyConstantSums
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.3.12: logarithms, for ℝ and off the branch cut for ℂ -/

namespace OSR.Rubi.S4_3_12

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule3_both_signs_v2fractional_real : CRule.HoldsFX rule3_both_signs.heads rule3_both_signs .real := by
  refine ⟨by simp [Supported, rule3_both_signs.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerCalc.realWith E
  have fc := FunCalc.realWith E
  simp [rule3_both_signs, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two, withExt_abs, withExt_abs_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hp : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hu : HasDerivAt (fun v => Real.cos (a + b * v + c * v ^ 2)) (-Real.sin (a + b * t + c * t ^ 2) * (b + c * (2 * t))) t :=
    (Real.hasDerivAt_cos _).comp t hp
  have h0 : ∀ᶠ v in 𝓝 t, Real.cos (a + b * v + c * v ^ 2) ≠ 0 := hF
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  obtain ⟨hr, hc⟩ := hcs
  refine ⟨⟨h0.mono fun v hv => abs_pos.2 hv, .inl hc⟩, ?_⟩
  refine ((hl.const_mul (-(e * (c⁻¹ * 2⁻¹)))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change -(e * Real.log |Real.cos (a + b * v + c * v ^ 2)| * (c⁻¹ * 2⁻¹)) = _
    rw [Real.log_abs]
    ring
  · change _ = (d + e * t) * Real.tan (a + b * t + c * t ^ 2)
    rw [Real.tan_eq_sin_div_cos]
    generalize Real.sin (a + b * t + c * t ^ 2) = S at *
    generalize Real.cos (a + b * t + c * t ^ 2) = C at *
    field_simp
    linear_combination (-1 : ℝ) * S * hr

theorem rule3_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule3_offCut.conditions rule3_offCut.body rule3_offCut.offCutComplex := by
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have hc : env "c" ≠ 0 := ne_of_condF hcs "c" (by simp [rule3_offCut])
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF], (varies_sin_quadratic (t := t) (a := env "a" + Real.pi / 2) (b := env "b") hc).congr fun v => by
    rw [show env "a" + Real.pi / 2 + env "b" * v + env "c" * v ^ 2 = env "a" + env "b" * v + env "c" * v ^ 2 + Real.pi / 2 by ring, Complex.sin_add_pi_div_two]
    simp [evalF, K.pow_two]
    rfl⟩

theorem rule3_offCut_v2fractional_complex : CRule.HoldsFX rule3_offCut.heads rule3_offCut .complex := by
  refine ⟨by simp [Supported, rule3_offCut.heads], fun E hE => ⟨rule3_offCut_cut E, ?_⟩⟩
  change AntiderivHoldsUnderF _ _ "x" rule3_offCut.conditions (cutAway rule3_offCut.body rule3_offCut.offCutComplex)
    rule3_offCut.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  have fc := FunCalc.complexWith E
  simp [rule3_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hp : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hu : HasDerivAt (fun v => Complex.cos (a + b * v + c * v ^ 2)) (-Complex.sin (a + b * t + c * t ^ 2) * (b + c * (2 * t))) t :=
    (Complex.hasDerivAt_cos _).comp t hp
  have h0 : ∀ᶠ v in 𝓝 t, Complex.cos (a + b * v + c * v ^ 2) ≠ 0 := hF
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  obtain ⟨hr, hc⟩ := hcs
  refine ⟨⟨hC.mono fun v hv => Complex.slitPlane_ne_zero hv, .inl hc⟩, ?_⟩
  refine ((hl.const_mul (-(e * (c⁻¹ * 2⁻¹)))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change -(e * Complex.log (Complex.cos (a + b * v + c * v ^ 2)) * (c⁻¹ * 2⁻¹)) = _
    ring
  · change _ = (d + e * t) * Complex.tan (a + b * t + c * t ^ 2)
    rw [Complex.tan_eq_sin_div_cos]
    generalize Complex.sin (a + b * t + c * t ^ 2) = S at *
    generalize Complex.cos (a + b * t + c * t ^ 2) = C at *
    field_simp
    linear_combination (-1 : ℂ) * S * hr

theorem rule4_both_signs_v2fractional_real : CRule.HoldsFX rule4_both_signs.heads rule4_both_signs .real := by
  refine ⟨by simp [Supported, rule4_both_signs.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerCalc.realWith E
  have fc := FunCalc.realWith E
  simp [rule4_both_signs, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two, withExt_abs, withExt_abs_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hp : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hu : HasDerivAt (fun v => Real.sin (a + b * v + c * v ^ 2)) (Real.cos (a + b * t + c * t ^ 2) * (b + c * (2 * t))) t :=
    (Real.hasDerivAt_sin _).comp t hp
  have h0 : ∀ᶠ v in 𝓝 t, Real.sin (a + b * v + c * v ^ 2) ≠ 0 := hF
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  obtain ⟨hr, hc⟩ := hcs
  refine ⟨⟨h0.mono fun v hv => abs_pos.2 hv, .inl hc⟩, ?_⟩
  refine ((hl.const_mul ((e * (c⁻¹ * 2⁻¹)))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change e * Real.log |Real.sin (a + b * v + c * v ^ 2)| * (c⁻¹ * 2⁻¹) = _
    rw [Real.log_abs]
    ring
  · change _ = (d + e * t) * Real.cot (a + b * t + c * t ^ 2)
    rw [Real.cot_eq_cos_div_sin]
    generalize Real.sin (a + b * t + c * t ^ 2) = S at *
    generalize Real.cos (a + b * t + c * t ^ 2) = C at *
    field_simp
    linear_combination (-1 : ℝ) * C * hr

theorem rule4_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule4_offCut.conditions rule4_offCut.body rule4_offCut.offCutComplex := by
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have hc : env "c" ≠ 0 := ne_of_condF hcs "c" (by simp [rule4_offCut])
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF], (varies_sin_quadratic (t := t) (a := env "a") (b := env "b") hc).congr fun v => by
    simp [evalF, K.pow_two]
    rfl⟩

theorem rule4_offCut_v2fractional_complex : CRule.HoldsFX rule4_offCut.heads rule4_offCut .complex := by
  refine ⟨by simp [Supported, rule4_offCut.heads], fun E hE => ⟨rule4_offCut_cut E, ?_⟩⟩
  change AntiderivHoldsUnderF _ _ "x" rule4_offCut.conditions (cutAway rule4_offCut.body rule4_offCut.offCutComplex)
    rule4_offCut.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  have fc := FunCalc.complexWith E
  simp [rule4_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hp : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hu : HasDerivAt (fun v => Complex.sin (a + b * v + c * v ^ 2)) (Complex.cos (a + b * t + c * t ^ 2) * (b + c * (2 * t))) t :=
    (Complex.hasDerivAt_sin _).comp t hp
  have h0 : ∀ᶠ v in 𝓝 t, Complex.sin (a + b * v + c * v ^ 2) ≠ 0 := hF
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  obtain ⟨hr, hc⟩ := hcs
  refine ⟨⟨hC.mono fun v hv => Complex.slitPlane_ne_zero hv, .inl hc⟩, ?_⟩
  refine ((hl.const_mul ((e * (c⁻¹ * 2⁻¹)))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change e * Complex.log (Complex.sin (a + b * v + c * v ^ 2)) * (c⁻¹ * 2⁻¹) = _
    ring
  · change _ = (d + e * t) * Complex.cot (a + b * t + c * t ^ 2)
    rw [Complex.cot_eq_cos_div_sin]
    generalize Complex.sin (a + b * t + c * t ^ 2) = S at *
    generalize Complex.cos (a + b * t + c * t ^ 2) = C at *
    field_simp
    linear_combination (-1 : ℂ) * C * hr

end OSR.Rubi.S4_3_12
