module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Rubi.C4.S4_1_1_2.StatedHalfAngleFactors
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantPairs
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrigonometricRadicands
public import OSR.Toolkit.WeightedIntegral

@[expose] public section

/-! # Rubi section 4.1.1.2: two integrals with the factor √(1 + cos(e + f x)) -/

namespace OSR.Rubi.S4_1_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule11_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (N : TrigNear I P)
    (hB : Bases I P rule11_offCut.conditions rule11_offCut.body F' [((.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule11_offCut.conditions F' rule11_offCut.result rule11_offCut.integrals := by
  refine L.slope_pair hB _ _ (by rfl) (by rfl) (by decide) (by decide) (by decide) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule11_offCut] at hc hF hz hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨h1, a0, f0⟩ := hc
  obtain ⟨hA, hG, G0⟩ := hF
  have U0 := L.pow.ne_zero _ _ hz
  have hU := L.root_of_half _ _ 1 hz (by norm_num)
  have q := L.fn.sq (e + f * x)
  have b0 : b ≠ 0 := by
    rintro rfl
    exact a0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1))
  have hG2 := L.root_sq _ hG
  have C0 : I.cos (e + f * x) ≠ 0 := fun h => G0 (by
    rw [h, mul_zero] at hG2 ⊢
    exact pow_eq_zero_iff two_ne_zero |>.1 hG2)
  have V0 : a + b * I.sin (e + f * x) ≠ 0 := fun h => C0 (by
    refine pow_eq_zero_iff two_ne_zero |>.1 (mul_left_cancel₀ (pow_ne_zero 2 b0) ?_)
    linear_combination b ^ 2 * q - h1 + (a - b * I.sin (e + f * x)) * h)
  have hU2 := L.root_sq _ hU
  have hV2 := L.root_sq _ hA
  have R1 := L.root_ne hU U0
  have R2 := L.root_ne hA V0
  generalize I.root (1 + I.cos (e + f * x)) 2 = X at *
  generalize I.root (a + b * I.sin (e + f * x)) 2 = Y at *
  generalize I.root (g * I.cos (e + f * x)) 2 = G at *
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = c at *
  have hD : (a + a * c + b * s) ^ 2 = 2 * a * ((1 + c) * (a + b * s)) := by linear_combination (c ^ 2 - 1) * h1 + b ^ 2 * q
  have k0 := mul_ne_zero (mul_ne_zero two_ne_zero a0) (mul_ne_zero U0 V0)
  have D0 : a + a * c + b * s ≠ 0 := fun h => k0 (by rw [← hD, h]; ring)
  have s1 := factor_pair_slope (U' := -s * f) (V' := b * (c * f)) (D' := a * (-s * f) + b * (c * f)) U0 V0 D0 hD
    (by linear_combination (-2 * f * s * c) * h1)
  refine ⟨⟨⟨hU, hG, G0⟩, ⟨hG, hU⟩, mul_ne_zero G0 R1⟩,
    ⟨⟨⟨⟨a0, U0, hU⟩, V0, hA⟩, D0⟩, ⟨⟨b0, U0, hU⟩, V0, hA⟩, D0⟩, ⟨s1, s1⟩, ?_⟩
  generalize hDd : a + a * c + b * s = D at *
  linear_combination (norm := (field_simp; ring)) a * Y / (D * G) * hU2 + Y / (D * G) * hDd

theorem rule11_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule11_offCut.conditions rule11_offCut.body rule11_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule11_offCut] at hc hF
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule11_offCut],
    ((varies_cosine (E := E) (t := t) (a := env "e") (show env "f" ≠ 0 by tauto)).const_add 1).congr fun v => by slope_values [rule11_offCut]⟩

theorem rule11_offCut_v2fractional_complex : CRule.HoldsFX rule11_offCut.heads rule11_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule11_offCut.heads]) rule11_offCut_cut (.inl rfl)
    fun E => rule11_offCut_holdsF (Laws.complexWith E) (TrigNear.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule11_offCut]))

theorem rule11_nonzero_radicand_isolated (E : Ext ℝ) :
    ExcludedIsolatedF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule11_nonzero_radicand.conditions rule11_nonzero_radicand.body rule11_nonzero_radicand.excluded := by
  have L := Laws.realWith E
  intro env hcs t _ e he
  have hc := L.conds_of hcs
  slope_values [rule11_nonzero_radicand] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.sin_isolated (env "e") (f := env "f") (by tauto) t).mono fun v hv => ?_
  have q := L.fn.sq (env "e" + env "f" * v)
  refine ⟨by simp [DefinedF], fun h => hv (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩
  simp [evalF] at h
  linear_combination q + (1 - (Interp.real.withExt E).cos (env "e" + env "f" * v)) * h

theorem rule11_nonzero_radicand_v2fractional_real : CRule.HoldsFX rule11_nonzero_radicand.heads rule11_nonzero_radicand .real :=
  ⟨by simp [Supported, rule11_nonzero_radicand.heads], fun E _ => ⟨rule11_nonzero_radicand_isolated E,
    rule11_offCut_holdsF (Laws.realWith E) (TrigNear.realWith E) (bases_real E _ _ [(.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))] _ fun env hc x hF hp z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have hp := hp _ (List.mem_singleton.2 rfl)
      slope_values [rule11_nonzero_radicand] at hp ⊢
      exact .inl (lt_of_le_of_ne (by linarith [Real.neg_one_le_cos (env "e" + env "f" * x), show (Interp.real.withExt E).cos (env "e" + env "f" * x) = Real.cos (env "e" + env "f" * x) from rfl]) (Ne.symm hp)))⟩⟩

theorem rule18_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (N : TrigNear I P)
    (hB : Bases I P rule18_offCut.conditions rule18_offCut.body F' [((.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule18_offCut.conditions F' rule18_offCut.result rule18_offCut.integrals := by
  refine L.slope_pair_neg hB _ _ (by rfl) (by rfl) (by decide) (by decide) (by decide) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule18_offCut] at hc hF hz hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨h1, a0, f0, g0⟩ := hc
  obtain ⟨hG, hA, A0⟩ := hF
  have U0 := L.pow.ne_zero _ _ hz
  have hU := L.root_of_half _ _ 1 hz (by norm_num)
  have q := L.fn.sq (e + f * x)
  have b0 : b ≠ 0 := by
    rintro rfl
    exact a0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1))
  have hG2 := L.root_sq _ hG
  have C1 := N.cos_ne (a := 0) (b := g) (c := e) (d := f) (t := x) (hN.mono fun v hv => by simpa using hv.1) (by simpa using g0) (.inl f0)
  have C0 : I.cos (e + f * x) ≠ 0 := fun h => C1 (by rw [h]; ring)
  have V0 : a + b * I.sin (e + f * x) ≠ 0 := fun h => A0 (by
    have h2 := L.root_sq _ hA
    rw [h] at h2
    rw [h]
    exact pow_eq_zero_iff two_ne_zero |>.1 h2)
  have G0 : I.root (g * I.cos (e + f * x)) 2 ≠ 0 := L.root_ne hG (mul_ne_zero g0 C0)
  have hU2 := L.root_sq _ hU
  have hV2 := L.root_sq _ hA
  have R1 := L.root_ne hU U0
  have R2 := L.root_ne hA V0
  generalize I.root (1 + I.cos (e + f * x)) 2 = X at *
  generalize I.root (a + b * I.sin (e + f * x)) 2 = Y at *
  generalize I.root (g * I.cos (e + f * x)) 2 = G at *
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = c at *
  have hD : (a + a * c + b * s) ^ 2 = 2 * a * ((1 + c) * (a + b * s)) := by linear_combination (c ^ 2 - 1) * h1 + b ^ 2 * q
  have k0 := mul_ne_zero (mul_ne_zero two_ne_zero a0) (mul_ne_zero U0 V0)
  have D0 : a + a * c + b * s ≠ 0 := fun h => k0 (by rw [← hD, h]; ring)
  have s1 := factor_pair_slope (U' := -s * f) (V' := b * (c * f)) (D' := a * (-s * f) + b * (c * f)) U0 V0 D0 hD
    (by linear_combination (-2 * f * s * c) * h1)
  have hE : (b + b * c + a * s) ^ 2 = 2 * a * ((1 + c) * (a + b * s)) := by
    linear_combination (c ^ 2 - 1 + s ^ 2 - (1 + c) ^ 2) * h1 + b ^ 2 * q
  have E0 : b + b * c + a * s ≠ 0 := fun h => k0 (by rw [← hE, h]; ring)
  have s2 := factor_pair_slope (U' := -s * f) (V' := b * (c * f)) (D' := b * (-s * f) + a * (c * f)) U0 V0 E0 hE
    (by linear_combination (2 * f * (s + s * c)) * h1)
  have key : (a + b * s) * (1 + c) * (b + b * c + a * s) - (a + b * s) * s * (a + a * c + b * s) =
      c * (a + a * c + b * s) * (b + b * c + a * s) := by
    refine mul_left_cancel₀ a0 ?_
    linear_combination (a + a * c + b * s) * (-(a * b) * q - s * h1) + ((a + b * s) * (1 + c) - c * (a + a * c + b * s)) * (s * h1)
  refine ⟨⟨⟨hU, hG, G0⟩, ⟨hG, hU⟩, mul_ne_zero G0 R1⟩,
    ⟨⟨⟨⟨g0, U0, hU⟩, V0, hA⟩, D0⟩, ⟨⟨g0, U0, hU⟩, V0, hA⟩, E0⟩, ⟨s1, s2⟩, ?_⟩
  generalize a + a * c + b * s = D at *
  generalize b + b * c + a * s = E at *
  linear_combination (norm := (field_simp; ring)) (g * E * X ^ 2 - g * s * D) / (G * Y * D * E) * hV2 + g * E * (a + b * s) / (G * Y * D * E) * hU2 -
    1 / (G * Y) * hG2 + g / (G * Y * D * E) * key

theorem rule18_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule18_offCut.conditions rule18_offCut.body rule18_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule18_offCut] at hc hF
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule18_offCut],
    ((varies_cosine (E := E) (t := t) (a := env "e") (show env "f" ≠ 0 by tauto)).const_add 1).congr fun v => by slope_values [rule18_offCut]⟩

theorem rule18_offCut_v2fractional_complex : CRule.HoldsFX rule18_offCut.heads rule18_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule18_offCut.heads]) rule18_offCut_cut (.inl rfl)
    fun E => rule18_offCut_holdsF (Laws.complexWith E) (TrigNear.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule18_offCut]))

theorem rule18_nonzero_radicand_isolated (E : Ext ℝ) :
    ExcludedIsolatedF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule18_nonzero_radicand.conditions rule18_nonzero_radicand.body rule18_nonzero_radicand.excluded := by
  have L := Laws.realWith E
  intro env hcs t _ e he
  have hc := L.conds_of hcs
  slope_values [rule18_nonzero_radicand] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.sin_isolated (env "e") (f := env "f") (by tauto) t).mono fun v hv => ?_
  have q := L.fn.sq (env "e" + env "f" * v)
  refine ⟨by simp [DefinedF], fun h => hv (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩
  simp [evalF] at h
  linear_combination q + (1 - (Interp.real.withExt E).cos (env "e" + env "f" * v)) * h

theorem rule18_nonzero_radicand_v2fractional_real : CRule.HoldsFX rule18_nonzero_radicand.heads rule18_nonzero_radicand .real :=
  ⟨by simp [Supported, rule18_nonzero_radicand.heads], fun E _ => ⟨rule18_nonzero_radicand_isolated E,
    rule18_offCut_holdsF (Laws.realWith E) (TrigNear.realWith E) (bases_real E _ _ [(.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))] _ fun env hc x hF hp z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have hp := hp _ (List.mem_singleton.2 rfl)
      slope_values [rule18_nonzero_radicand] at hp ⊢
      exact .inl (lt_of_le_of_ne (by linarith [Real.neg_one_le_cos (env "e" + env "f" * x), show (Interp.real.withExt E).cos (env "e" + env "f" * x) = Real.cos (env "e" + env "f" * x) from rfl]) (Ne.symm hp)))⟩⟩

end OSR.Rubi.S4_1_1_2
