module

public import OSR.Rubi.C4.S4_3_1_1.StatedLogarithms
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

/-! # Rubi section 4.3.1.1: logarithms, for ℝ and off the branch cut for ℂ -/

namespace OSR.Rubi.S4_3_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule3_both_signs_v2fractional_real : CRule.HoldsFX rule3_both_signs.heads rule3_both_signs .real := by
  refine ⟨by simp [Supported, rule3_both_signs.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerCalc.realWith E
  have fc := FunCalc.realWith E
  simp [rule3_both_signs, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two, withExt_abs, withExt_abs_defined] at hcs hF ⊢
  generalize env "c" = c, env "d" = d at *
  have hp : HasDerivAt (fun v => c + d * v) d t :=
    (((hasDerivAt_id' t).const_mul d).const_add c).congr_deriv (mul_one d)
  obtain ⟨⟨hkd, hk⟩, hd⟩ := hcs
  have hu : HasDerivAt (fun v => ((Interp.real.withExt E).ext.fn "k" [c, d]) * Real.cos (c + d * v)) (((Interp.real.withExt E).ext.fn "k" [c, d]) * (-Real.sin (c + d * t) * d)) t :=
    ((Real.hasDerivAt_cos _).comp t hp).const_mul _
  have h0 : ∀ᶠ v in 𝓝 t, ((Interp.real.withExt E).ext.fn "k" [c, d]) * Real.cos (c + d * v) ≠ 0 := hF.mono fun v hv => mul_ne_zero hk hv
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).lnDefined (|((Interp.real.withExt E).ext.fn "k" [c, d])| * |Real.cos (c + d * v)|) := h0.mono fun v hv => by rw [← abs_mul]; exact abs_pos.2 hv
  refine ⟨⟨⟨hkd, hL⟩, .inl hd⟩, ?_⟩
  refine ((hl.const_mul (-d⁻¹)).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change -(Real.log (|((Interp.real.withExt E).ext.fn "k" [c, d])| * |Real.cos (c + d * v)|) * d⁻¹) = -d⁻¹ * Real.log (((Interp.real.withExt E).ext.fn "k" [c, d]) * Real.cos (c + d * v))
    rw [← abs_mul, Real.log_abs]
    ring
  · change _ = Real.tan (c + d * t)
    have h2 := (mul_ne_zero_iff.1 h1).2
    rw [Real.tan_eq_sin_div_cos]
    field_simp

theorem rule3_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule3_offCut.conditions rule3_offCut.body rule3_offCut.offCutComplex := by
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have hd := ne_of_condF hcs "d" (by simp [rule3_offCut])
  have hk := hcs _ (List.mem_of_getElem? (i := 0) rfl)
  simp [CondF, DefinedF, evalF, evalArgsF, DefinedArgsF] at hk
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hk.1],
    ((varies_cosine (E := E) (t := t) (a := env "c") hd).const_mul hk.2).congr fun v => by simp [evalF, evalArgsF]⟩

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
  generalize env "c" = c, env "d" = d at *
  replace hC := hC.2
  have hp : HasDerivAt (fun v => c + d * v) d t :=
    (((hasDerivAt_id' t).const_mul d).const_add c).congr_deriv (mul_one d)
  obtain ⟨⟨hkd, hk⟩, hd⟩ := hcs
  have hu : HasDerivAt (fun v => ((Interp.complex.withExt E).ext.fn "k" [c, d]) * Complex.cos (c + d * v)) (((Interp.complex.withExt E).ext.fn "k" [c, d]) * (-Complex.sin (c + d * t) * d)) t :=
    ((Complex.hasDerivAt_cos _).comp t hp).const_mul _
  have h0 : ∀ᶠ v in 𝓝 t, ((Interp.complex.withExt E).ext.fn "k" [c, d]) * Complex.cos (c + d * v) ≠ 0 := hF.mono fun v hv => mul_ne_zero hk hv
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).lnDefined (((Interp.complex.withExt E).ext.fn "k" [c, d]) * Complex.cos (c + d * v)) := hC.mono fun v hv => Complex.slitPlane_ne_zero hv
  refine ⟨⟨⟨hkd, hL⟩, .inl hd⟩, ?_⟩
  refine ((hl.const_mul (-d⁻¹)).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change -(Complex.log (((Interp.complex.withExt E).ext.fn "k" [c, d]) * Complex.cos (c + d * v)) * d⁻¹) = -d⁻¹ * Complex.log (((Interp.complex.withExt E).ext.fn "k" [c, d]) * Complex.cos (c + d * v))
    ring
  · change _ = Complex.tan (c + d * t)
    have h2 := (mul_ne_zero_iff.1 h1).2
    rw [Complex.tan_eq_sin_div_cos]
    field_simp

end OSR.Rubi.S4_3_1_1
