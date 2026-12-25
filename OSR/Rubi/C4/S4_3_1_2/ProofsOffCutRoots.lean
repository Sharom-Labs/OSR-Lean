module

public import OSR.Rubi.C4.S4_3_1_2.StatedOffCutRoots
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantSums
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.ThreeHalfPower
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.3.1.2: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi.S4_3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule14_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hB : Bases I P rule14_offCut.conditions rule14_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule14_offCut.conditions F' rule14_offCut.result rule14_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule14_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, b0, f0⟩ := hc
  obtain ⟨⟨hd, hu⟩, ⟨hT, hA⟩, A0⟩ := hF
  obtain ⟨hu, u0, R0, eu⟩ := power_three_halves L (hu.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn)
  have hz' : I.rootDefined (a + -1 * b * I.tan (e + f * x)) 2 := L.root_of_half _ _ 1 hz (by norm_num)
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.root_ne hz' w0
  have d0 := left_ne_zero_of_mul u0
  have c0 := L.fn.sec_ne _ hd
  have g1 := FnDeriv.sec L.fn hd rfl
  have v0 := L.fn.sec_ne_zero hd
  have rA := L.of_root_ne hA A0
  have q := L.fn.sq (e + f * x)
  have g2 := FnDeriv.tan L.fn hT rfl
  have t2 : (1 + I.tan (e + f * x) ^ 2) * I.cos (e + f * x) ^ 2 = 1 := by
    rw [L.fn.tan_eq]
    field_simp
    linear_combination q
  have t0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := left_ne_zero_of_mul (t2 ▸ one_ne_zero)
  have e1 : (a + -1 * b * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) = -b ^ 2 * (1 + I.tan (e + f * x) ^ 2) := by linear_combination h1
  have sl : 2⁻¹ * (-1 * b * ((1 + I.tan (e + f * x) ^ 2) * f) * (a + -1 * b * I.tan (e + f * x))⁻¹) +
      2⁻¹ * (b * ((1 + I.tan (e + f * x) ^ 2) * f) * (a + b * I.tan (e + f * x))⁻¹) = I.tan (e + f * x) * f := by
    have i1 : (a + -1 * b * I.tan (e + f * x))⁻¹ = (a + b * I.tan (e + f * x)) * (-b ^ 2 * (1 + I.tan (e + f * x) ^ 2))⁻¹ := by
      rw [← e1]; field_simp
    have i2 : (a + b * I.tan (e + f * x))⁻¹ = (a + -1 * b * I.tan (e + f * x)) * (-b ^ 2 * (1 + I.tan (e + f * x) ^ 2))⁻¹ := by
      rw [← e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ w0, one_mul]
    rw [i1, i2]
    generalize I.tan (e + f * x) = T at *
    generalize 1 + T ^ 2 = U at *
    field_simp
    ring
  refine ⟨⟨⟨hd, hu⟩, hT, hz'⟩, ⟨⟨d0, hd, v0, g1⟩, ⟨⟨hT, w0, g2⟩, hz'⟩, ⟨hT, rA, g2⟩, hA⟩, ?_, ?_⟩
  · rw [sl]
    field_simp
    try ring
  · rw [eu]
    generalize I.root (d * I.fn .sec (e + f * x)) 2 = R at *
    generalize I.root (a + -1 * b * I.tan (e + f * x)) 2 = W at *
    generalize I.root (a + b * I.tan (e + f * x)) 2 = Q at *
    field_simp

theorem rule14_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule14_offCut.conditions rule14_offCut.body rule14_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule14_offCut] at hc' hF
  simp only [rule14_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule14_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((varies_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule14_offCut]
      try ring⟩

theorem rule14_offCut_v2fractional_complex : CRule.HoldsFX rule14_offCut.heads rule14_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule14_offCut.heads]) rule14_offCut_cut (.inl rfl)
    fun E => rule14_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule14_offCut]))

theorem rule33_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hB : Bases I P rule33_offCut.conditions rule33_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule33_offCut.conditions F' rule33_offCut.result rule33_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule33_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, b0, f0⟩ := hc
  obtain ⟨⟨hu, hT, hA⟩, h0⟩ := hF
  have A0 := right_ne_zero_of_mul h0
  obtain ⟨hu, u0, R0, eu⟩ := power_three_halves L (hu.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn)
  have hz' : I.rootDefined (a + -1 * b * I.tan (e + f * x)) 2 := L.root_of_half _ _ 1 hz (by norm_num)
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.root_ne hz' w0
  have d0 := left_ne_zero_of_mul u0
  have c0 := L.fn.tan_ne _ hT
  have rA := L.of_root_ne hA A0
  have q := L.fn.sq (e + f * x)
  have g2 := FnDeriv.tan L.fn hT rfl
  have t2 : (1 + I.tan (e + f * x) ^ 2) * I.cos (e + f * x) ^ 2 = 1 := by
    rw [L.fn.tan_eq]
    field_simp
    linear_combination q
  have t0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := left_ne_zero_of_mul (t2 ▸ one_ne_zero)
  have e1 : (a + -1 * b * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) = -b ^ 2 * (1 + I.tan (e + f * x) ^ 2) := by linear_combination h1
  have sl : 2⁻¹ * (-1 * b * ((1 + I.tan (e + f * x) ^ 2) * f) * (a + -1 * b * I.tan (e + f * x))⁻¹) +
      2⁻¹ * (b * ((1 + I.tan (e + f * x) ^ 2) * f) * (a + b * I.tan (e + f * x))⁻¹) = I.tan (e + f * x) * f := by
    have i1 : (a + -1 * b * I.tan (e + f * x))⁻¹ = (a + b * I.tan (e + f * x)) * (-b ^ 2 * (1 + I.tan (e + f * x) ^ 2))⁻¹ := by
      rw [← e1]; field_simp
    have i2 : (a + b * I.tan (e + f * x))⁻¹ = (a + -1 * b * I.tan (e + f * x)) * (-b ^ 2 * (1 + I.tan (e + f * x) ^ 2))⁻¹ := by
      rw [← e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ w0, one_mul]
    rw [i1, i2]
    generalize I.tan (e + f * x) = T at *
    generalize 1 + T ^ 2 = U at *
    field_simp
    ring
  refine ⟨⟨⟨hT, hz'⟩, hu, R0⟩, ⟨⟨⟨d0, c0⟩, ⟨hT, w0, g2⟩, hz'⟩, ⟨hT, rA, g2⟩, hA⟩, ?_, ?_⟩
  · rw [add_assoc, sl, L.fn.tan_eq]
    field_simp
    try ring
  · rw [eu]
    generalize I.root (d * I.cos (e + f * x)) 2 = R at *
    generalize I.root (a + -1 * b * I.tan (e + f * x)) 2 = W at *
    generalize I.root (a + b * I.tan (e + f * x)) 2 = Q at *
    field_simp

theorem rule33_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule33_offCut.conditions rule33_offCut.body rule33_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule33_offCut] at hc' hF
  simp only [rule33_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule33_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((varies_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule33_offCut]
      try ring⟩

theorem rule33_offCut_v2fractional_complex : CRule.HoldsFX rule33_offCut.heads rule33_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule33_offCut.heads]) rule33_offCut_cut (.inl rfl)
    fun E => rule33_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule33_offCut]))

end OSR.Rubi.S4_3_1_2
