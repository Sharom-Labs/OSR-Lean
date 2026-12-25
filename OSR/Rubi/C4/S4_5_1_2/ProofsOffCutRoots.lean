module

public import OSR.Rubi.C4.S4_5_1_2.StatedOffCutRoots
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

/-! # Rubi section 4.5.1.2: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi.S4_5_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule64_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hB : Bases I P rule64_offCut.conditions rule64_offCut.body F'
      [((.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule64_offCut.conditions F' rule64_offCut.result rule64_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule64_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨d0, f0⟩ := hc
  obtain ⟨⟨hd, hu⟩, -, h0⟩ := hF
  obtain ⟨hu, u0, R0, eu⟩ := power_three_halves L (hu.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn)
  have hz' : I.rootDefined (d * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 hz (by norm_num)
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.root_ne hz' w0
  have s0 := L.fn.csc_ne _ hd
  have g1 := FnDeriv.csc L.fn hd rfl
  have v0 := L.fn.csc_ne_zero hd
  have b0 : b + a * I.sin (e + f * x) ≠ 0 := by
    intro h
    rw [L.fn.csc_eq] at h0
    exact h0 (by field_simp; linear_combination h)
  refine ⟨⟨hz', mul_ne_zero W0 b0⟩, ⟨⟨d0, ⟨d0, s0⟩, hz'⟩, ⟨d0, hd, v0, g1⟩, hu⟩, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    field_simp
    try ring
  · rw [eu]
    generalize I.root (d * I.fn .csc (e + f * x)) 2 = R at *
    generalize I.root (d * I.sin (e + f * x)) 2 = W at *
    rw [L.fn.csc_eq] at *
    generalize I.sin (e + f * x) = s at *
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    field_simp

theorem rule64_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule64_offCut.conditions rule64_offCut.body rule64_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule64_offCut] at hc' hF
  simp only [rule64_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule64_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rule64_offCut]
      try ring⟩

theorem rule64_offCut_v2fractional_complex : CRule.HoldsFX rule64_offCut.heads rule64_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule64_offCut.heads]) rule64_offCut_cut (.inl rfl)
    fun E => rule64_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule64_offCut]))

theorem rule74_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hB : Bases I P rule74_offCut.conditions rule74_offCut.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule74_offCut.conditions F' rule74_offCut.result rule74_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule74_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, f0⟩ := hc
  obtain ⟨⟨hd, hu⟩, ⟨-, hA⟩, A0⟩ := hF
  obtain ⟨hu, u0, R0, eu⟩ := power_three_halves L (hu.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn)
  have hz' : I.rootDefined (b + a * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 hz (by norm_num)
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.root_ne hz' w0
  have d0 := left_ne_zero_of_mul u0
  have s0 := L.fn.csc_ne _ hd
  have g1 := FnDeriv.csc L.fn hd rfl
  have v0 := L.fn.csc_ne_zero hd
  have rA := L.of_root_ne hA A0
  refine ⟨⟨hz', mul_ne_zero s0 W0⟩, ⟨⟨⟨d0, ⟨d0, hd, v0, g1⟩, hu⟩, w0, hz'⟩, ⟨hd, rA, g1⟩, hA⟩, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize I.sin (e + f * x) = s at *
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * s := ⟨_, rfl⟩
    rw [← hW] at w0 ⊢
    field_simp
    rw [hW]
    ring
  · rw [eu, L.fn.csc_eq]
    generalize I.root (d * (I.sin (e + f * x))⁻¹) 2 = R at *
    generalize I.root (a + b * (I.sin (e + f * x))⁻¹) 2 = Q at *
    rw [L.fn.csc_eq] at A0
    field_simp

theorem rule74_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule74_offCut.conditions rule74_offCut.body rule74_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule74_offCut] at hc' hF
  simp only [rule74_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule74_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "a")) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule74_offCut]
      try ring⟩

theorem rule74_offCut_v2fractional_complex : CRule.HoldsFX rule74_offCut.heads rule74_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule74_offCut.heads]) rule74_offCut_cut (.inl rfl)
    fun E => rule74_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule74_offCut]))

end OSR.Rubi.S4_5_1_2
