module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Rubi.C4.S4_5_1_2.StatedOffCutConjugateRadicands
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantPairs
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.5.1.2: powers with the radicands a + b csc(e + f x) and a - b csc(e + f x), off the branch cuts -/

namespace OSR.Rubi.S4_5_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule39_offCut_substF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (U : Unscale I P) (S : PosCalc I) (hM : OpenMaps 𝕜)
    (hB : Bases I P rule39_offCut.conditions rule39_offCut.body F' [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule39_offCut.conditions F' rule39_offCut.result rule39_offCut.integrals rule39_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule39_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, ha, ⟨b0, hq⟩, f0⟩ := hc
  obtain ⟨⟨hs, hX⟩, -, hD⟩ := hF
  obtain ⟨z1, z2⟩ := hz
  have a0 : a ≠ 0 := (L.root_of_pos _ ha).2
  have hC := hq
  have hk : I.lt 0 (d * b⁻¹) := by
    have := S.mul _ _ (S.inv _ ha) hC
    rwa [show a⁻¹ * (a * d * b⁻¹) = (d * b⁻¹) by field_simp] at this
  have k0 : (d * b⁻¹) ≠ 0 := (L.root_of_pos _ hk).2
  have d0 : d ≠ 0 := fun h => k0 (by rw [h]; ring)
  have s0 := L.fn.csc_ne _ hs
  have hct := L.fn.cot_of _ s0
  have D1 := FnDeriv.cot L.fn hct rfl
  have D2 := FnDeriv.csc L.fn hs rfl
  have q := L.fn.sq (e + f * x)
  have ut : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -q
  have u0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have X0 := L.pow.ne_zero _ _ z1
  have Y0 := L.pow.ne_zero _ _ z2
  have rX := L.root_of_half _ _ 1 z1 (by norm_num)
  have rY := L.root_of_half _ _ 1 z2 (by norm_num)
  have RX := L.root_sq _ rX
  have RY := L.root_sq _ rY
  have RX0 := L.root_ne rX X0
  have RY0 := L.root_ne rY Y0
  have F0 := mul_ne_zero (L.alg.ne_zero _ _ hX) (L.alg.ne_zero _ _ hD)
  have m0 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hXY : (a + b * I.fn .csc (e + f * x)) * (a + -1 * b * I.fn .csc (e + f * x)) = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by
    linear_combination I.fn .csc (e + f * x) ^ 2 * h1 - a ^ 2 * ut
  have t0 : I.fn .cot (e + f * x) ≠ 0 := fun h => mul_ne_zero X0 Y0 (by rw [hXY, h]; ring)
  have sl := quotient_pair_slope (X' := b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))
    (Y' := -1 * b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))
    (t' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) X0 Y0 t0 hXY (by
      linear_combination -2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * h1 + 2 * a ^ 2 * I.fn .cot (e + f * x) * f * ut)
  have eD : d * I.fn .csc (e + f * x) = (d * b⁻¹) * (b * I.fn .csc (e + f * x)) := by field_simp
  rw [eD] at hD F0 ⊢
  obtain ⟨v0, eP⟩ := U.split L.alg (.inr hk) hD
  have V0 : (b * I.fn .csc (e + f * x)) ≠ 0 := mul_ne_zero b0 u0
  have eA : (a * d * b⁻¹) = a * (d * b⁻¹) := by ring
  have pC := L.pow_of_pos (p := n) hC
  have pA := L.pow_of_pos (p := n) ha
  have pA2 := L.pow_of_pos (p := n + -1 * 2) ha
  have eC : P.pow (a * d * b⁻¹) n = P.pow a n * P.pow (d * b⁻¹) n := by
    rw [eA] at pC ⊢
    exact (U.split L.alg (.inr ha) pC).2
  have A0 := L.alg.ne_zero _ _ pA
  have eA2 : P.pow a (n + -1 * 2) = P.pow a n * (a ^ 2)⁻¹ := by
    rw [show n + -1 * 2 = n + ((-2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_add_int _ _ _ a0, zpow_neg]
    norm_cast
  obtain ⟨v1, e1⟩ := L.alg.combo L.pow 1 0 (-1) (n + -1) v0 v0 (by push_cast; ring)
  obtain ⟨p1, e2⟩ := L.alg.combo L.pow 1 (-1) 0 (m + -1 * 2⁻¹) hX z1 (by push_cast; ring)
  have e3 : a + -1 * (a + -1 * b * I.fn .csc (e + f * x)) = (b * I.fn .csc (e + f * x)) := by ring
  have e4 : 2 * a + -1 * (a + -1 * b * I.fn .csc (e + f * x)) = a + b * I.fn .csc (e + f * x) := by ring
  rw [e3, e4]
  refine ⟨⟨hs, D2⟩, ⟨⟨v1, p1⟩, rY, RY0⟩, ⟨⟨⟨m0, ⟨⟨a0, d0⟩, b0⟩, pC⟩, hct, t0, D1⟩, ⟨⟨⟨a0, pA2⟩, f0⟩, ⟨hs, X0, D2⟩, rX⟩, ⟨hs, Y0, D2⟩, rY⟩,
    sl, ?_, .inl F0⟩
  rw [e1, e2, eP, eC, eA2, L.pow_half _ X0]
  simp only [zpow_one, zpow_neg, zpow_zero, mul_one]
  have key : I.root (a + b * I.fn .csc (e + f * x)) 2 ^ 2 * I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 ^ 2 = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by
    rw [RX, RY, hXY]
  generalize P.pow (a + b * I.fn .csc (e + f * x)) m = M at *
  generalize P.pow (b * I.fn .csc (e + f * x)) n = V at *
  generalize P.pow (d * b⁻¹) n = K at *
  generalize P.pow a n = A at *
  generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = G at *
  generalize I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 = H at *
  generalize I.fn .cot (e + f * x) = t at *
  generalize I.fn .csc (e + f * x) = u at *
  linear_combination (norm := (field_simp; ring)) (-(M * V * K) / (G ^ 2 * H ^ 2)) * key

theorem rule39_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule39_offCut.conditions rule39_offCut.body rule39_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule39_offCut] at hc hF
  have b0 : env "b" ≠ 0 := by
    intro h
    exact hc.2.2.1.1 h
  have hd := hF.mono fun v hv => (show (Interp.complex.withExt E).fnDefined .csc (env "e" + env "f" * v) by tauto)
  have hv := varies_cosecant (E := E) (a := env "e") (show env "f" ≠ 0 by tauto) hd
  simp only [rule39_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hd.mono fun v hv => by slope_values [rule39_offCut]; tauto, ((hv.const_mul b0).const_add (env "a")).congr fun v => by slope_values [rule39_offCut]⟩
  · exact ⟨hd.mono fun v hv => by slope_values [rule39_offCut]; tauto, ((hv.const_mul (neg_ne_zero.2 b0)).const_add (env "a")).congr fun v => by slope_values [rule39_offCut]; ring⟩

theorem rule39_offCut_v2fractional_complex : CRule.HoldsFX rule39_offCut.heads rule39_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule39_offCut.heads]) rule39_offCut_cut
    fun E => rule39_offCut_substF (Laws.complexWith E) Unscale.complex (PosCalc.complex E) openMaps_complex (bases_complex E _ _ _ _ _ (by simp [rule39_offCut]))

theorem rule40_corrected_substF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (U : Unscale I P) (S : PosCalc I) (hM : OpenMaps 𝕜)
    (hB : Bases I P rule40_corrected.conditions rule40_corrected.body F' [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule40_corrected.conditions F' rule40_corrected.result rule40_corrected.integrals rule40_corrected.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule40_corrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, -, ha, -, ⟨b0, hq⟩, -, f0, -⟩ := hc
  obtain ⟨⟨hs, hX⟩, -, hD⟩ := hF
  obtain ⟨z1, z2⟩ := hz
  have a0 : a ≠ 0 := (L.root_of_pos _ ha).2
  have hC : I.lt 0 (-1 * a * d * b⁻¹) := by
    have := S.sub _ _ hq
    rwa [show 0 - a * d * b⁻¹ = -1 * a * d * b⁻¹ by ring] at this
  have hk : I.lt 0 (-(d * b⁻¹)) := by
    have := S.mul _ _ (S.inv _ ha) hC
    rwa [show a⁻¹ * (-1 * a * d * b⁻¹) = (-(d * b⁻¹)) by field_simp] at this
  have k0 : (-(d * b⁻¹)) ≠ 0 := (L.root_of_pos _ hk).2
  have d0 : d ≠ 0 := fun h => k0 (by rw [h]; ring)
  have s0 := L.fn.csc_ne _ hs
  have hct := L.fn.cot_of _ s0
  have D1 := FnDeriv.cot L.fn hct rfl
  have D2 := FnDeriv.csc L.fn hs rfl
  have q := L.fn.sq (e + f * x)
  have ut : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -q
  have u0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have X0 := L.pow.ne_zero _ _ z1
  have Y0 := L.pow.ne_zero _ _ z2
  have rX := L.root_of_half _ _ 1 z1 (by norm_num)
  have rY := L.root_of_half _ _ 1 z2 (by norm_num)
  have RX := L.root_sq _ rX
  have RY := L.root_sq _ rY
  have RX0 := L.root_ne rX X0
  have RY0 := L.root_ne rY Y0
  have F0 := mul_ne_zero (L.alg.ne_zero _ _ hX) (L.alg.ne_zero _ _ hD)
  have m0 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hXY : (a + b * I.fn .csc (e + f * x)) * (a + -1 * b * I.fn .csc (e + f * x)) = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by
    linear_combination I.fn .csc (e + f * x) ^ 2 * h1 - a ^ 2 * ut
  have t0 : I.fn .cot (e + f * x) ≠ 0 := fun h => mul_ne_zero X0 Y0 (by rw [hXY, h]; ring)
  have sl := quotient_pair_slope (X' := b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))
    (Y' := -1 * b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))
    (t' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) X0 Y0 t0 hXY (by
      linear_combination -2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * h1 + 2 * a ^ 2 * I.fn .cot (e + f * x) * f * ut)
  have eD : d * I.fn .csc (e + f * x) = (-(d * b⁻¹)) * (-(b * I.fn .csc (e + f * x))) := by field_simp
  rw [eD] at hD F0 ⊢
  obtain ⟨v0, eP⟩ := U.split L.alg (.inr hk) hD
  have V0 : (-(b * I.fn .csc (e + f * x))) ≠ 0 := neg_ne_zero.2 (mul_ne_zero b0 u0)
  have eA : (-1 * a * d * b⁻¹) = a * (-(d * b⁻¹)) := by ring
  have pC := L.pow_of_pos (p := n) hC
  have pA := L.pow_of_pos (p := n) ha
  have pA2 := L.pow_of_pos (p := n + -2) ha
  have eC : P.pow (-1 * a * d * b⁻¹) n = P.pow a n * P.pow (-(d * b⁻¹)) n := by
    rw [eA] at pC ⊢
    exact (U.split L.alg (.inr ha) pC).2
  have A0 := L.alg.ne_zero _ _ pA
  have eA2 : P.pow a (n + -2) = P.pow a n * (a ^ 2)⁻¹ := by
    rw [show n + -2 = n + ((-2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_add_int _ _ _ a0, zpow_neg]
    norm_cast
  obtain ⟨v1, e1⟩ := L.alg.combo L.pow 1 0 (-1) (n + -1) v0 v0 (by push_cast; ring)
  obtain ⟨p1, e2⟩ := L.alg.combo L.pow 1 (-1) 0 (m + -1 * 2⁻¹) hX z1 (by push_cast; ring)
  have e3 : a + -1 * (a + b * I.fn .csc (e + f * x)) = (-(b * I.fn .csc (e + f * x))) := by ring
  have e4 : 2 * a + -1 * (a + b * I.fn .csc (e + f * x)) = a + -1 * b * I.fn .csc (e + f * x) := by ring
  rw [e3, e4]
  refine ⟨⟨hs, D2⟩, ⟨⟨p1, v1⟩, rY, RY0⟩, ⟨⟨⟨m0, ⟨⟨⟨m0, a0⟩, d0⟩, b0⟩, pC⟩, hct, t0, D1⟩, ⟨⟨⟨a0, pA2⟩, f0⟩, ⟨hs, X0, D2⟩, rX⟩, ⟨hs, Y0, D2⟩, rY⟩,
    sl, ?_, .inl F0⟩
  rw [e1, e2, eP, eC, eA2, L.pow_half _ X0]
  simp only [zpow_one, zpow_neg, zpow_zero, mul_one]
  have key : I.root (a + b * I.fn .csc (e + f * x)) 2 ^ 2 * I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 ^ 2 = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by
    rw [RX, RY, hXY]
  generalize P.pow (a + b * I.fn .csc (e + f * x)) m = M at *
  generalize P.pow (-(b * I.fn .csc (e + f * x))) n = V at *
  generalize P.pow (-(d * b⁻¹)) n = K at *
  generalize P.pow a n = A at *
  generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = G at *
  generalize I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 = H at *
  generalize I.fn .cot (e + f * x) = t at *
  generalize I.fn .csc (e + f * x) = u at *
  linear_combination (norm := (field_simp; ring)) (-(M * V * K) / (G ^ 2 * H ^ 2)) * key

theorem rule40_corrected_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule40_corrected.conditions rule40_corrected.body rule40_corrected.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule40_corrected] at hc hF
  have b0 : env "b" ≠ 0 := by
    intro h
    exact hc.2.2.2.2.1.1 h
  have hd := hF.mono fun v hv => (show (Interp.complex.withExt E).fnDefined .csc (env "e" + env "f" * v) by tauto)
  have hv := varies_cosecant (E := E) (a := env "e") (show env "f" ≠ 0 by tauto) hd
  simp only [rule40_corrected, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hd.mono fun v hv => by slope_values [rule40_corrected]; tauto, ((hv.const_mul b0).const_add (env "a")).congr fun v => by slope_values [rule40_corrected]⟩
  · exact ⟨hd.mono fun v hv => by slope_values [rule40_corrected]; tauto, ((hv.const_mul (neg_ne_zero.2 b0)).const_add (env "a")).congr fun v => by slope_values [rule40_corrected]; ring⟩

theorem rule40_corrected_v2fractional_complex : CRule.HoldsFX rule40_corrected.heads rule40_corrected .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule40_corrected.heads]) rule40_corrected_cut
    fun E => rule40_corrected_substF (Laws.complexWith E) Unscale.complex (PosCalc.complex E) openMaps_complex (bases_complex E _ _ _ _ _ (by simp [rule40_corrected]))

end OSR.Rubi.S4_5_1_2
