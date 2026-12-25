module

public import OSR.HeadSemantics
public import OSR.Heads.CosIntegral
public import OSR.Heads.CoshIntegral
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.SinIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Rubi.C4.S4_1_12.StatedOffCutIntegralFunctions
public import OSR.Rubi.C8.S8_4.Lemmas
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.12: CosIntegral, off the branch cut -/

namespace OSR.Rubi.S4_1_12

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule26_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule26_offCut.conditions rule26_offCut.body rule26_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule26_offCut] at hc hF
  obtain rfl := List.mem_singleton.1 he
  exact ⟨hF.mono fun v hv => by slope_values [rule26_offCut]; exact hv.1,
    ((((Varies.var t).pow (show env "n" ≠ 0 by tauto) (hF.mono fun v hv => by
      have h : (PowerExt.complexWith E).powDefined v (env "n") := hv.1
      simpa [PowerExt.complexWith] using h)).const_mul (show env "d" ≠ 0 by tauto))).congr fun v => by
        slope_values [rule26_offCut]; try simp [PowerExt.complexWith]⟩

theorem rule26_offCut_v2fractional_complex : CRule.HoldsFX rule26_offCut.heads rule26_offCut .complex := by
  refine ⟨by simp [Supported, rule26_offCut.heads, Heads.cosIntegral, Heads.coshIntegral, Heads.imaginaryUnit], fun E hE => ⟨rule26_offCut_cut E, ?_⟩⟩
  change AntiderivHoldsUnderF _ _ "x" rule26_offCut.conditions (cutAway rule26_offCut.body rule26_offCut.offCutComplex) rule26_offCut.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  have ci := S8_4.cosIntegralCalc_complex (fun h hh => hE h (by simp [rule26_offCut.heads] at hh ⊢; simp [hh]))
  simp [rule26_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, CondF, ci.head, ci.dom, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "d" = d, env "n" = n at *
  obtain ⟨d0, n0⟩ := hcs
  have hn := hF.1.self_of_nhds
  have t0 := K.ne_zero _ _ hn
  have hD := K.deriv _ _ hn
  have e2 : (PowerExt.complexWith E).pow t (n - 1) = (PowerExt.complexWith E).pow t n * t⁻¹ := by
    have := K.pow_add_int t n (-1) t0
    rw [show n - 1 = n + ((-1 : ℤ) : ℂ) by push_cast; ring, this, zpow_neg_one]
  obtain ⟨G', hG, hg⟩ := ci.deriv _ hC.2.self_of_nhds
  have hC' := HasDerivAt.comp t (show HasDerivAt _ G' ((fun x => d * (PowerExt.complexWith E).pow x n) t) from hG) (hD.const_mul d)
  refine ⟨⟨hC, .inl n0⟩, (hC'.mul_const n⁻¹).congr_deriv ?_⟩
  have hg' : G' * (d * (PowerExt.complexWith E).pow t n) = Complex.cos (d * (PowerExt.complexWith E).pow t n) := hg
  show _ = Complex.cos _ * t⁻¹
  rw [← hg', e2]
  field_simp

end OSR.Rubi.S4_1_12
