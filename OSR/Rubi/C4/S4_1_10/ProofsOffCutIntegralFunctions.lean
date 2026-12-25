module

public import OSR.HeadSemantics
public import OSR.Heads.CosIntegral
public import OSR.Heads.CoshIntegral
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.SinIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Rubi.C4.S4_1_10.StatedOffCutIntegralFunctions
public import OSR.Rubi.C8.S8_4.Lemmas
public import OSR.Rubi.C8.S8_5.Lemmas
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.10: CosIntegral and CoshIntegral, off the branch cut -/

namespace OSR.Rubi.S4_1_10

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule7_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule7_offCut.conditions rule7_offCut.body rule7_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule7_offCut] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule7_offCut]; try tauto,
    (((Varies.var t).const_mul (show env "f" ≠ 0 by tauto)).const_add (env "e" + -1 * (Interp.complex.withExt E).pi * 2⁻¹)).congr fun v => by slope_values [rule7_offCut]; try ring⟩

theorem rule7_offCut_v2fractional_complex : CRule.HoldsFX rule7_offCut.heads rule7_offCut .complex := by
  refine ⟨by simp [Supported, rule7_offCut.heads, Heads.cosIntegral, Heads.coshIntegral, Heads.imaginaryUnit], fun E hE => ⟨rule7_offCut_cut E, ?_⟩⟩
  change AntiderivHoldsUnderF _ _ "x" rule7_offCut.conditions (cutAway rule7_offCut.body rule7_offCut.offCutComplex) rule7_offCut.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  have ci := S8_4.cosIntegralCalc_complex (fun h hh => hE h (by simp [rule7_offCut.heads] at hh ⊢; simp [hh]))
  simp [rule7_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, CondF, ci.head, ci.dom, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, f0, d0⟩ := hcs
  have hz := hC.self_of_nhds
  have w0 : c + d * t ≠ 0 := hF.self_of_nhds.elim id (fun h => K.ne_zero _ _ h)
  obtain ⟨G', hG, hg⟩ := ci.deriv _ hz
  have hA : HasDerivAt (fun x => e + -((Interp.complex.withExt E).pi * 2⁻¹) + f * x) _ t := ((hasDerivAt_id' t).const_mul f).const_add (e + -((Interp.complex.withExt E).pi * 2⁻¹))
  have hC' := HasDerivAt.comp t (show HasDerivAt _ G' ((fun x => e + -((Interp.complex.withExt E).pi * 2⁻¹) + f * x) t) from hG) hA
  refine ⟨⟨hC, .inl d0⟩, (hC'.mul_const d⁻¹).congr_deriv ?_⟩
  have e1 : (Interp.complex.withExt E).sin (e + f * t) = Complex.cos (e + -((Interp.complex.withExt E).pi * 2⁻¹) + f * t) := by
    show Complex.sin (e + f * t) = Complex.cos (e + -((Real.pi : ℂ) * 2⁻¹) + f * t)
    rw [show e + -((Real.pi : ℂ) * 2⁻¹) + f * t = e + f * t - Real.pi / 2 by ring, Complex.cos_sub_pi_div_two]
  have h2 : (e + -((Interp.complex.withExt E).pi * 2⁻¹) + f * t) * d = f * (c + d * t) := by linear_combination (norm := (field_simp; ring)) h1
  rw [e1, ← show G' * (e + -((Interp.complex.withExt E).pi * 2⁻¹) + f * t) = Complex.cos (e + -((Interp.complex.withExt E).pi * 2⁻¹) + f * t) from hg]
  linear_combination (norm := (field_simp; ring)) (-G' / (d * (c + d * t))) * h2

theorem rule6_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule6_offCut.conditions rule6_offCut.body rule6_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule6_offCut] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule6_offCut]; try tauto,
    (((Varies.var t).const_mul (show env "f" * env "fz" ≠ 0 from (mul_ne_zero (by tauto) (by tauto)))).const_add (env "c" * env "f" * env "fz" * (env "d")⁻¹)).congr fun v => by slope_values [rule6_offCut]; try ring⟩

theorem rule6_offCut_v2fractional_complex : CRule.HoldsFX rule6_offCut.heads rule6_offCut .complex := by
  refine ⟨by simp [Supported, rule6_offCut.heads, Heads.cosIntegral, Heads.coshIntegral, Heads.imaginaryUnit], fun E hE => ⟨rule6_offCut_cut E, ?_⟩⟩
  change AntiderivHoldsUnderF _ _ "x" rule6_offCut.conditions (cutAway rule6_offCut.body rule6_offCut.offCutComplex) rule6_offCut.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  have ci := S8_5.coshIntegralCalc_complex (fun h hh => hE h (by simp [rule6_offCut.heads] at hh ⊢; simp [hh]))
  have eI := imaginaryUnit_complex (l := rule6_offCut.heads) (by simp [rule6_offCut.heads]) hE
  simp [rule6_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, CondF, ci.head, ci.dom, K.pow_neg_one, K.pow_two, eI] at hcs hF hC ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "fz" = fz at *
  obtain ⟨⟨-, h1⟩, f0, z0, d0⟩ := hcs
  have hz := hC.2.self_of_nhds
  have w0 : c + d * t ≠ 0 := hF.2.self_of_nhds.elim id (fun h => K.ne_zero _ _ h)
  obtain ⟨G', hG, hg⟩ := ci.deriv _ hz
  have hA : HasDerivAt (fun x => c * f * fz * d⁻¹ + f * fz * x) _ t := ((hasDerivAt_id' t).const_mul (f * fz)).const_add (c * f * fz * d⁻¹)
  have hC' := HasDerivAt.comp t (show HasDerivAt _ G' ((fun x => c * f * fz * d⁻¹ + f * fz * x) t) from hG) hA
  refine ⟨⟨⟨hC.1, hC.2⟩, .inl d0⟩, (hC'.mul_const d⁻¹).congr_deriv ?_⟩
  have eJ : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := eI.1
  rw [eJ] at h1 ⊢
  have e1 : (Interp.complex.withExt E).sin (e + f * (fz * Complex.I) * t) = Complex.cosh (c * f * fz * d⁻¹ + f * fz * t) := by
    show Complex.sin (e + f * (fz * Complex.I) * t) = Complex.cosh (c * f * fz * d⁻¹ + f * fz * t)
    have h3 : d * (e + -((Real.pi : ℂ) * 2⁻¹)) + -(c * f * fz * Complex.I) = 0 := h1
    rw [show e + f * (fz * Complex.I) * t = ((c * f * fz * d⁻¹ + f * fz * t) * Complex.I) + Real.pi / 2 by linear_combination (norm := (field_simp; ring)) d⁻¹ * h3,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I]
  have h2 : (c * f * fz * d⁻¹ + f * fz * t) * d = (f * fz) * (c + d * t) := by linear_combination (norm := (field_simp; ring)) 0
  rw [e1, ← show G' * (c * f * fz * d⁻¹ + f * fz * t) = Complex.cosh (c * f * fz * d⁻¹ + f * fz * t) from hg]
  linear_combination (norm := (field_simp; ring)) (-G' / (d * (c + d * t))) * h2

theorem rule5_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule5_offCut.conditions rule5_offCut.body rule5_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule5_offCut] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule5_offCut]; try tauto,
    (((Varies.var t).const_mul (show -(env "f" * env "fz") ≠ 0 from neg_ne_zero.2 (mul_ne_zero (by tauto) (by tauto)))).const_add (-1 * env "c" * env "f" * env "fz" * (env "d")⁻¹)).congr fun v => by slope_values [rule5_offCut]; try ring⟩

theorem rule5_offCut_v2fractional_complex : CRule.HoldsFX rule5_offCut.heads rule5_offCut .complex := by
  refine ⟨by simp [Supported, rule5_offCut.heads, Heads.cosIntegral, Heads.coshIntegral, Heads.imaginaryUnit], fun E hE => ⟨rule5_offCut_cut E, ?_⟩⟩
  change AntiderivHoldsUnderF _ _ "x" rule5_offCut.conditions (cutAway rule5_offCut.body rule5_offCut.offCutComplex) rule5_offCut.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  have ci := S8_5.coshIntegralCalc_complex (fun h hh => hE h (by simp [rule5_offCut.heads] at hh ⊢; simp [hh]))
  have eI := imaginaryUnit_complex (l := rule5_offCut.heads) (by simp [rule5_offCut.heads]) hE
  simp [rule5_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, CondF, ci.head, ci.dom, K.pow_neg_one, K.pow_two, eI] at hcs hF hC ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "fz" = fz at *
  obtain ⟨⟨-, h1⟩, f0, z0, d0⟩ := hcs
  have hz := hC.2.self_of_nhds
  have w0 : c + d * t ≠ 0 := hF.2.self_of_nhds.elim id (fun h => K.ne_zero _ _ h)
  obtain ⟨G', hG, hg⟩ := ci.deriv _ hz
  have hA : HasDerivAt (fun x => -(c * f * fz * d⁻¹) + -(f * fz * x)) _ t := ((hasDerivAt_id' t).const_mul (f * fz)).neg.const_add (-(c * f * fz * d⁻¹))
  have hC' := HasDerivAt.comp t (show HasDerivAt _ G' ((fun x => -(c * f * fz * d⁻¹) + -(f * fz * x)) t) from hG) hA
  refine ⟨⟨⟨hC.1, hC.2⟩, .inl d0⟩, (hC'.mul_const d⁻¹).congr_deriv ?_⟩
  have eJ : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := eI.1
  rw [eJ] at h1 ⊢
  have e1 : (Interp.complex.withExt E).sin (e + f * (fz * Complex.I) * t) = Complex.cosh (-(c * f * fz * d⁻¹) + -(f * fz * t)) := by
    show Complex.sin (e + f * (fz * Complex.I) * t) = Complex.cosh (-(c * f * fz * d⁻¹) + -(f * fz * t))
    have h3 : d * (e + -((Real.pi : ℂ) * 2⁻¹)) + -(c * f * fz * Complex.I) = 0 := h1
    rw [show e + f * (fz * Complex.I) * t = -((-(c * f * fz * d⁻¹) + -(f * fz * t)) * Complex.I) + Real.pi / 2 by linear_combination (norm := (field_simp; ring)) d⁻¹ * h3,
      Complex.sin_add_pi_div_two, Complex.cos_neg, Complex.cos_mul_I]
  have h2 : (-(c * f * fz * d⁻¹) + -(f * fz * t)) * d = -(f * fz) * (c + d * t) := by linear_combination (norm := (field_simp; ring)) 0
  rw [e1, ← show G' * (-(c * f * fz * d⁻¹) + -(f * fz * t)) = Complex.cosh (-(c * f * fz * d⁻¹) + -(f * fz * t)) from hg]
  linear_combination (norm := (field_simp; ring)) (-G' / (d * (c + d * t))) * h2

end OSR.Rubi.S4_1_10
