module

public import OSR.Rubi.C4.S4_5_2_1.StatedOffCutConjugateRadicand
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantPairs
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionOpenMap
public import OSR.Toolkit.VariesTrigonometricSquares
public import OSR.Toolkit.WeightedIntegral

@[expose] public section

/-! # Rubi section 4.5.2.1: a factor with the radicand a - b csc(e + f x), off the branch cut -/

namespace OSR.Rubi.S4_5_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule39_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule39_offCut.conditions rule39_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule39_offCut.conditions F' rule39_offCut.result
      rule39_offCut.integrals rule39_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule39_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, ⟨j, hj⟩, b0, f0⟩ := hc
  obtain ⟨⟨hs, hX⟩, -, hC⟩ := hF
  have a0 : a ≠ 0 := fun h => b0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h] at h1; linear_combination -h1))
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
  have X0 := L.pow.ne_zero _ _ hX
  have Y0 := L.pow.ne_zero _ _ hz
  have rX := L.root_of_half _ _ (j + 1) hX (by push_cast; linear_combination hj)
  have rY := L.root_of_half _ _ 1 hz (by norm_num)
  have RX := L.root_sq _ rX
  have RY := L.root_sq _ rY
  have RX0 := L.root_ne rX X0
  have RY0 := L.root_ne rY Y0
  have F0 := mul_ne_zero (L.alg.ne_zero _ _ hX) (L.alg.ne_zero _ _ hC)
  have hXY : (a + b * I.fn .csc (e + f * x)) * (a + -1 * b * I.fn .csc (e + f * x)) = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by
    linear_combination I.fn .csc (e + f * x) ^ 2 * h1 - a ^ 2 * ut
  have t0 : I.fn .cot (e + f * x) ≠ 0 := fun h => mul_ne_zero X0 Y0 (by rw [hXY, h]; ring)
  have sl := quotient_pair_slope (X' := b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f)) (Y' := -1 * b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))
    (t' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) X0 Y0 t0 hXY (by
      linear_combination -2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * h1 + 2 * a ^ 2 * I.fn .cot (e + f * x) * f * ut)
  have p1 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m + -1 * 2⁻¹) := by rw [hj]; exact L.pow.int_defined _ j X0
  have eX : P.pow (a + b * I.fn .csc (e + f * x)) m = I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)) ^ j := by
    rw [show m = 2⁻¹ + (j : 𝕜) by linear_combination hj, L.pow.pow_add_int _ _ _ X0, L.pow_half _ X0]
  have key : I.root (a + b * I.fn .csc (e + f * x)) 2 ^ 2 * I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 ^ 2 = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by rw [RX, RY, hXY]
  refine ⟨⟨hs, D2⟩, ⟨⟨p1, hC⟩, rY, mul_ne_zero u0 RY0⟩, ⟨⟨a0, hct, t0, D1⟩, ⟨f0, ⟨hs, X0, D2⟩, rX⟩, ⟨hs, Y0, D2⟩, rY⟩,
    sl, ?_, .inl F0⟩
  rw [eX, hj, L.pow.pow_int]
  generalize (a + b * I.fn .csc (e + f * x)) ^ j = A at *
  generalize P.pow (c + d * I.fn .csc (e + f * x)) n = V at *
  generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = G at *
  generalize I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 = H at *
  generalize I.fn .cot (e + f * x) = t at *
  generalize I.fn .csc (e + f * x) = u at *
  linear_combination (norm := (field_simp; ring)) (-(G * A * V) / (G ^ 2 * H ^ 2)) * key

theorem rule39_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule39_offCut.conditions rule39_offCut.body rule39_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule39_offCut] at hc' hF
  simp only [rule39_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule39_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((varies_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule39_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule39_offCut_v2fractional_complex : CRule.HoldsFX rule39_offCut.heads rule39_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule39_offCut.heads]) rule39_offCut_cut
    fun E => rule39_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule39_offCut]))

end OSR.Rubi.S4_5_2_1
