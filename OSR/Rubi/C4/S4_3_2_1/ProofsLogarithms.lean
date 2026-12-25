module

public import OSR.Rubi.C4.S4_3_2_1.StatedLogarithms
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

/-! # Rubi section 4.3.2.1: logarithms, for ℝ and off the branch cut for ℂ -/

namespace OSR.Rubi.S4_3_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule9_both_signs_v2fractional_real : CRule.HoldsFX rule9_both_signs.heads rule9_both_signs .real := by
  refine ⟨by simp [Supported, rule9_both_signs.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerCalc.realWith E
  have fc := FunCalc.realWith E
  simp [rule9_both_signs, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two, withExt_abs, withExt_abs_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hp : HasDerivAt (fun v => e + f * v) f t :=
    (((hasDerivAt_id' t).const_mul f).const_add e).congr_deriv (mul_one f)
  obtain ⟨hr, ⟨hkd, hk⟩, hb, hf⟩ := hcs
  obtain ⟨hF1, hF2⟩ := hF
  have hu : HasDerivAt (fun v => ((Interp.real.withExt E).ext.fn "k" [a, e, f, b]) * (a * Real.cos (e + f * v) + b * Real.sin (e + f * v)))
      (((Interp.real.withExt E).ext.fn "k" [a, e, f, b]) * (a * (-Real.sin (e + f * t) * f) + b * (Real.cos (e + f * t) * f))) t :=
    (((((Real.hasDerivAt_cos _).comp t hp).const_mul a)).add
      (((Real.hasDerivAt_sin _).comp t hp).const_mul b)).const_mul _
  have hw : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 ∧ a + b * Real.tan (e + f * v) ≠ 0 :=
    (hF1.and hF2).mono fun v hv => ⟨hv.1, K.ne_of_closed_neg_one hv.2⟩
  have h0 : ∀ᶠ v in 𝓝 t, ((Interp.real.withExt E).ext.fn "k" [a, e, f, b]) * (a * Real.cos (e + f * v) + b * Real.sin (e + f * v)) ≠ 0 := hw.mono fun v hv => mul_ne_zero hk (by
    have h3 := mul_ne_zero hv.1 hv.2
    rwa [Real.tan_eq_sin_div_cos, show Real.cos (e + f * v) * (a + b * (Real.sin (e + f * v) / Real.cos (e + f * v))) =
      a * Real.cos (e + f * v) + b * Real.sin (e + f * v) from by have := hv.1; field_simp] at h3)
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).lnDefined (|((Interp.real.withExt E).ext.fn "k" [a, e, f, b])| * |a * Real.cos (e + f * v) + b * Real.sin (e + f * v)|) := h0.mono fun v hv => by rw [← abs_mul]; exact abs_pos.2 hv
  refine ⟨⟨.inl ⟨hb, hf⟩, hkd, hL⟩, ?_⟩
  refine ((hl.const_mul (c * (f⁻¹ * b⁻¹))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change c * (f⁻¹ * b⁻¹) * Real.log (|((Interp.real.withExt E).ext.fn "k" [a, e, f, b])| * |a * Real.cos (e + f * v) + b * Real.sin (e + f * v)|) = c * (f⁻¹ * b⁻¹) * Real.log (((Interp.real.withExt E).ext.fn "k" [a, e, f, b]) * (a * Real.cos (e + f * v) + b * Real.sin (e + f * v)))
    rw [← abs_mul, Real.log_abs]
  · change _ = (c + d * Real.tan (e + f * t)) * (a + b * Real.tan (e + f * t))⁻¹
    have h2 := (mul_ne_zero_iff.1 h1).2
    have h3 := hw.self_of_nhds.1
    have h4 := hw.self_of_nhds.2
    rw [Real.tan_eq_sin_div_cos] at h4 ⊢
    generalize (Interp.real.withExt E).ext.fn "k" [a, e, f, b] = k at *
    generalize Real.sin (e + f * t) = S at *
    generalize Real.cos (e + f * t) = C at *
    have h5 : a * C + b * S ≠ 0 := h2
    rw [show a + b * (S / C) = (a * C + b * S) / C from by field_simp]
    field_simp
    linear_combination (-1 : ℝ) * S * hr

theorem rule9_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule9_offCut.conditions rule9_offCut.body rule9_offCut.offCutComplex := by
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have hb := ne_of_condF hcs "b" (by simp [rule9_offCut])
  have hf := ne_of_condF hcs "f" (by simp [rule9_offCut])
  have hk := hcs _ (List.mem_of_getElem? (i := 1) rfl)
  simp [CondF, DefinedF, evalF, evalArgsF, DefinedArgsF] at hk
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hk.1],
    ((varies_cosine_add_sine (E := E) (t := t) (a := env "a") (b := 0) (d := env "e") (.inr hb) hf).const_mul
      hk.2).congr fun v => by simp [evalF, evalArgsF]⟩

theorem rule9_offCut_v2fractional_complex : CRule.HoldsFX rule9_offCut.heads rule9_offCut .complex := by
  refine ⟨by simp [Supported, rule9_offCut.heads], fun E hE => ⟨rule9_offCut_cut E, ?_⟩⟩
  change AntiderivHoldsUnderF _ _ "x" rule9_offCut.conditions (cutAway rule9_offCut.body rule9_offCut.offCutComplex)
    rule9_offCut.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  have fc := FunCalc.complexWith E
  simp [rule9_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  replace hC := hC.2
  have hp : HasDerivAt (fun v => e + f * v) f t :=
    (((hasDerivAt_id' t).const_mul f).const_add e).congr_deriv (mul_one f)
  obtain ⟨hr, ⟨hkd, hk⟩, hb, hf⟩ := hcs
  obtain ⟨hF1, hF2⟩ := hF
  have hu : HasDerivAt (fun v => ((Interp.complex.withExt E).ext.fn "k" [a, e, f, b]) * (a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v)))
      (((Interp.complex.withExt E).ext.fn "k" [a, e, f, b]) * (a * (-Complex.sin (e + f * t) * f) + b * (Complex.cos (e + f * t) * f))) t :=
    (((((Complex.hasDerivAt_cos _).comp t hp).const_mul a)).add
      (((Complex.hasDerivAt_sin _).comp t hp).const_mul b)).const_mul _
  have hw : ∀ᶠ v in 𝓝 t, Complex.cos (e + f * v) ≠ 0 ∧ a + b * Complex.tan (e + f * v) ≠ 0 :=
    (hF1.and hF2).mono fun v hv => ⟨hv.1, K.ne_of_closed_neg_one hv.2⟩
  have h0 : ∀ᶠ v in 𝓝 t, ((Interp.complex.withExt E).ext.fn "k" [a, e, f, b]) * (a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v)) ≠ 0 := hw.mono fun v hv => mul_ne_zero hk (by
    have h3 := mul_ne_zero hv.1 hv.2
    rwa [Complex.tan_eq_sin_div_cos, show Complex.cos (e + f * v) * (a + b * (Complex.sin (e + f * v) / Complex.cos (e + f * v))) =
      a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v) from by have := hv.1; field_simp] at h3)
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).lnDefined (((Interp.complex.withExt E).ext.fn "k" [a, e, f, b]) * (a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v))) := hC.mono fun v hv => Complex.slitPlane_ne_zero hv
  refine ⟨⟨.inl ⟨hb, hf⟩, hkd, hL⟩, ?_⟩
  refine ((hl.const_mul (c * (f⁻¹ * b⁻¹))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change c * (f⁻¹ * b⁻¹) * Complex.log (((Interp.complex.withExt E).ext.fn "k" [a, e, f, b]) * (a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v))) = c * (f⁻¹ * b⁻¹) * Complex.log (((Interp.complex.withExt E).ext.fn "k" [a, e, f, b]) * (a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v)))
    rfl
  · change _ = (c + d * Complex.tan (e + f * t)) * (a + b * Complex.tan (e + f * t))⁻¹
    have h2 := (mul_ne_zero_iff.1 h1).2
    have h3 := hw.self_of_nhds.1
    have h4 := hw.self_of_nhds.2
    rw [Complex.tan_eq_sin_div_cos] at h4 ⊢
    generalize (Interp.complex.withExt E).ext.fn "k" [a, e, f, b] = k at *
    generalize Complex.sin (e + f * t) = S at *
    generalize Complex.cos (e + f * t) = C at *
    have h5 : a * C + b * S ≠ 0 := h2
    rw [show a + b * (S / C) = (a * C + b * S) / C from by field_simp]
    field_simp
    linear_combination (-1 : ℂ) * S * hr

end OSR.Rubi.S4_3_2_1
