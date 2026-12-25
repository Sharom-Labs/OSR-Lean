module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Rubi.C4.S4_5_1_1.StatedOffCutPositiveBase
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantPairs
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeightedIntegral

@[expose] public section

/-! # Rubi section 4.5.1.1: a power with a positive factor a, off the branch cuts -/

namespace OSR.Rubi.S4_5_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule13_offCut_substF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (U : Unscale I P) (hM : OpenMaps 𝕜)
    (hB : Bases I P rule13_offCut.conditions rule13_offCut.body F' [((.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule13_offCut.conditions F' rule13_offCut.result rule13_offCut.integrals rule13_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule13_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨h2, ha, d0⟩ := hc
  obtain ⟨hs, hX⟩ := hF
  obtain ⟨z1, z2⟩ := hz
  have a0 : a ≠ 0 := (L.root_of_pos _ ha).2
  have s0 := L.fn.csc_ne _ hs
  have hct := L.fn.cot_of _ s0
  have D1 := FnDeriv.cot L.fn hct rfl
  have D2 := FnDeriv.csc L.fn hs rfl
  have q := L.fn.sq (c + d * x)
  have ut : I.fn .csc (c + d * x) ^ 2 = 1 + I.fn .cot (c + d * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -q
  have u0 : I.fn .csc (c + d * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Z1 := L.pow.ne_zero _ _ z1
  have Z2 := L.pow.ne_zero _ _ z2
  have r1 := L.root_of_half _ _ 1 z1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have R1 := L.root_ne r1 Z1
  have R2 := L.root_ne r2 Z2
  have hXY : (1 + I.fn .csc (c + d * x)) * (1 + -1 * I.fn .csc (c + d * x)) = -1 * I.fn .cot (c + d * x) ^ 2 := by
    linear_combination -ut
  have t0 : I.fn .cot (c + d * x) ≠ 0 := fun h => mul_ne_zero Z1 Z2 (by rw [hXY, h]; ring)
  have sl := quotient_pair_slope (X' := -(I.fn .csc (c + d * x) * I.fn .cot (c + d * x)) * d)
    (Y' := -1 * (-(I.fn .csc (c + d * x) * I.fn .cot (c + d * x)) * d))
    (t' := -(1 + I.fn .cot (c + d * x) ^ 2) * d) Z1 Z2 t0 hXY (by
      linear_combination (-2 * I.fn .cot (c + d * x) * d * -1) * ut)
  obtain ⟨V, W, hV, hW, v1, w1, hR, hVW⟩ : ∃ V W : 𝕜, 1 + b * I.fn .csc (c + d * x) * a⁻¹ = V ∧
      1 + -1 * b * I.fn .csc (c + d * x) * a⁻¹ = W ∧ P.powDefined V 2⁻¹ ∧ P.powDefined W 2⁻¹ ∧
      I.root (1 + I.fn .csc (c + d * x)) 2 * I.root (1 + -1 * I.fn .csc (c + d * x)) 2 = I.root V 2 * I.root W 2 ∧
      V * W = -1 * I.fn .cot (c + d * x) ^ 2 := by
    rcases mul_eq_zero.1 (show (b - a) * (b + a) = 0 by linear_combination -h2) with h | h
    · obtain rfl := sub_eq_zero.1 h
      exact ⟨_, _, by field_simp, by field_simp, z1, z2, rfl, hXY⟩
    · obtain rfl := eq_neg_of_add_eq_zero_left h
      exact ⟨1 + -1 * I.fn .csc (c + d * x), 1 + I.fn .csc (c + d * x), by field_simp, by field_simp, z2, z1, mul_comm _ _, by rw [mul_comm]; exact hXY⟩
  have V0 := L.pow.ne_zero _ _ v1
  have W0 := L.pow.ne_zero _ _ w1
  have rV := L.root_of_half _ _ 1 v1 (by norm_num)
  have rW := L.root_of_half _ _ 1 w1 (by norm_num)
  have RV := L.root_sq _ rV
  have RW := L.root_sq _ rW
  have RV0 := L.root_ne rV V0
  have RW0 := L.root_ne rW W0
  have F0 := L.alg.ne_zero _ _ hX
  have eX : a + b * I.fn .csc (c + d * x) = a * V := by rw [← hV]; field_simp
  rw [eX] at hX F0 ⊢
  obtain ⟨v2, e1⟩ := U.split L.alg (.inr ha) hX
  have an := (L.alg.mul_base _ _ _ (.inr ha) hX v2).1
  obtain ⟨v3, e2⟩ := L.alg.combo L.pow 1 1 (-1) (n + -1 * 2⁻¹) v2 v1 (by push_cast; ring)
  simp only [mul_assoc d, hR]
  rw [hV, hW, e1]
  refine ⟨⟨hs, D2⟩, ⟨⟨a0, v3⟩, ⟨a0, rW⟩, mul_ne_zero u0 RW0⟩, ⟨⟨⟨a0, an⟩, hct, t0, D1⟩, ⟨d0, ⟨hs, Z1, D2⟩, r1⟩, ⟨hs, Z2, D2⟩, r2⟩,
    sl, ?_, .inl (by rw [← e1]; exact F0)⟩
  rw [e2, L.pow_half _ V0]
  simp only [zpow_one, zpow_neg]
  generalize P.pow V n = A at *
  generalize P.pow a n = B at *
  generalize I.root V 2 = G at *
  generalize I.root W 2 = H at *
  generalize I.fn .cot (c + d * x) = t at *
  generalize I.fn .csc (c + d * x) = u at *
  have key : G ^ 2 * H ^ 2 = -1 * t ^ 2 := by rw [RV, RW, hVW]
  rw [← RV]
  linear_combination (norm := (field_simp; ring)) (-(B * A) / (G ^ 2 * H ^ 2)) * key

theorem rule13_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule13_offCut.conditions rule13_offCut.body rule13_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule13_offCut] at hc hF
  have hd := hF.mono fun v hv => (show (Interp.complex.withExt E).fnDefined .csc (env "c" + env "d" * v) by tauto)
  have hv := varies_cosecant (E := E) (a := env "c") (show env "d" ≠ 0 by tauto) hd
  simp only [rule13_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hd.mono fun v hv => by slope_values [rule13_offCut]; tauto, (hv.const_add 1).congr fun v => by slope_values [rule13_offCut]⟩
  · exact ⟨hd.mono fun v hv => by slope_values [rule13_offCut]; tauto, ((hv.const_mul (show (-1 : ℂ) ≠ 0 by norm_num)).const_add 1).congr fun v => by slope_values [rule13_offCut]⟩

theorem rule13_offCut_v2fractional_complex : CRule.HoldsFX rule13_offCut.heads rule13_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule13_offCut.heads]) rule13_offCut_cut
    fun E => rule13_offCut_substF (Laws.complexWith E) Unscale.complex openMaps_complex (bases_complex E _ _ _ _ _ (by simp [rule13_offCut]))

end OSR.Rubi.S4_5_1_1
