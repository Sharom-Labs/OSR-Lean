module

public import OSR.HeadSemantics
public import OSR.Rubi.C4.S4_1_7.StatedIntegerPowerFactors
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.AbsoluteRatios
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ScaledIntegerPowers
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.7: a power of an integer power -/

namespace OSR.Rubi.S4_1_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule39_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hB : Bases I P rule39_offCut.conditions rule39_offCut.body F'
      [((.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))), (.app2 .mul (.var "n") (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule39_offCut.conditions F' rule39_offCut.result rule39_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule39_offCut] at hc hF hz ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  generalize I.ext.fn "ff" [e, f] = φ at *
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨⟨N, rfl⟩, ⟨hdφ, φ0⟩, f0, hdk, ⟨M, rfl⟩⟩ := hc
  obtain ⟨d1, d2, d3, val⟩ := scaled_integer_power L (v := I.ext.fn "u" [x]) (M := M) φ0 (show P.powDefined (b * P.pow (I.sin (e + f * x)) N) p by tauto) hz
  have W0 := L.pow.ne_zero _ _ hz
  have G0 := left_ne_zero_of_mul W0
  have B0 := L.pow.ne_zero _ _ (show P.powDefined (b * P.pow (I.sin (e + f * x)) N) p by tauto)
  have b0 := left_ne_zero_of_mul B0
  have dG := L.pow.int_defined _ N G0
  have dφ := L.pow.int_defined _ N φ0
  
  refine ⟨?_, ?_, ?_, val⟩
  · tauto
  · tauto
  · simp only [add_zero]
    ring

theorem rule39_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule39_offCut.conditions rule39_offCut.body rule39_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule39_offCut] at hc hF
  have f0 : env "f" ≠ 0 := by tauto
  have φ0 : ((Interp.complex.withExt E).ext.fn "ff" [env "e", env "f"])⁻¹ ≠ 0 := inv_ne_zero (by tauto)
  have hd : True := trivial
  simp only [rule39_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule39_offCut] at ⊢
      tauto,
    ((varies_sine (E := E) (t := t) (a := env "e") (b := env "f") f0).const_mul φ0).congr fun v => by
      slope_values [rule39_offCut]
      ring⟩

theorem rule39_offCut_v2fractional_complex : CRule.HoldsFX rule39_offCut.heads rule39_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule39_offCut.heads]) rule39_offCut_cut (.inl rfl)
    fun E => rule39_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule39_offCut]))

theorem rule39_real_form_v2fractional_real : CRule.HoldsFX rule39_real_form.heads rule39_real_form .real := by
  refine ⟨by simp [Supported, rule39_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t h0 => ?_
  simp only [Doms, and_true]
  slope_values [rule39_real_form] at hc h0 ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  simp only [L.fn.tan_eq, L.fn.sec_eq, show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  obtain ⟨⟨N, rfl⟩, hdφ, φ0⟩ := hc
  generalize (Interp.real.withExt E).ext.fn "ff" [e, f] = φ at *
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have g0' : (Interp.real.withExt E).sin (e + f * t) ≠ 0 := by
    refine real_base_ne (p := (N : ℝ)) ?_
    tauto
  have cG : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := cS
  simp only [Real.rpow_intCast] at h0 ⊢
  obtain ⟨K, hK⟩ := scaled_power_near (u := fun x => b * ((Interp.real.withExt E).sin (e + f * x)) ^ N) (w := fun x => ((Interp.real.withExt E).sin (e + f * x)) ^ N) (κ := b) (p := p) (t := t)
    (cG.zpow₀ N (.inl g0')) (.of_forall fun x => rfl) (by tauto)
  refine ⟨K * |φ| ^ (N * p), (hK).mono fun x hx hF => ?_⟩
  obtain ⟨w1, e1⟩ := hx
  beta_reduce at w1 e1
  have g1 : (Interp.real.withExt E).sin (e + f * x) ≠ 0 := by refine real_base_ne (p := (N : ℝ)) ?_; tauto
  have Z0 : (Interp.real.withExt E).sin (e + f * x) * φ⁻¹ ≠ 0 := mul_ne_zero g1 (inv_ne_zero φ0)
  have Z1 := abs_rpow_ne Z0 (N * p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hF.1, by tauto, .inl Z0⟩
  · exact ⟨hF.2, ⟨by tauto, .inl Z0⟩, Z1⟩
  · rw [e1, abs_zpow_rpow N φ0, mul_assoc, mul_assoc, mul_inv_cancel₀ Z1, mul_one]
  · rw [e1, abs_zpow_rpow N φ0]
    generalize |((Interp.real.withExt E).sin (e + f * x)) * φ⁻¹| ^ ((N : ℝ) * p) = Z
    ring

end OSR.Rubi.S4_1_7
