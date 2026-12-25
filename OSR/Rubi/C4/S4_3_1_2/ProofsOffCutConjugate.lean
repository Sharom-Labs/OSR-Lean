module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Rubi.C4.S4_3_1_2.StatedOffCutConjugate
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.IntegerPowerShift
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSums
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.3.1.2: the conjugate a - b tan(e + f x), off the branch cut -/

namespace OSR.Rubi.S4_3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule7_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hB : Bases I P rule7_offCut.conditions rule7_offCut.body F' [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule7_offCut.conditions F' rule7_offCut.result rule7_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule7_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, ⟨hk, j, hj⟩, b0, f0⟩ := hc
  obtain ⟨⟨hs, hm⟩, ht, hn⟩ := hF
  have a0 : a ≠ 0 := by
    rintro rfl
    exact b0 ((pow_eq_zero_iff two_ne_zero).1 (by linear_combination h1))
  have D0 := L.pow.ne_zero _ _ hm
  have d0 := left_ne_zero_of_mul D0
  have s0 := right_ne_zero_of_mul D0
  have A0 := L.pow.ne_zero _ _ hn
  have B0 := L.pow.ne_zero _ _ hz
  have q : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    have c0 := L.fn.tan_ne _ ht
    rw [L.fn.sec_eq, L.fn.tan_eq]
    have := L.fn.sq (e + f * x)
    field_simp
    linear_combination -this
  simp only [hj]
  have r1 : n + -1 * (j : 𝕜) = n + ((-j : ℤ) : 𝕜) := by push_cast; ring
  have r2 : 2 * (n + ((-j : ℤ) : 𝕜)) = m * ((-1 : ℤ) : 𝕜) + ((-(2 * j) : ℤ) : 𝕜) := by push_cast; linear_combination 2 * h2
  have r3 : 2 * (j : 𝕜) = ((2 * j : ℤ) : 𝕜) := by push_cast; ring
  rw [r1, r2, r3]
  obtain ⟨m1, m2⟩ := L.alg.mul_int _ _ (-1) hm
  have FT := FnDeriv.tan L.fn ht rfl
  refine ⟨⟨⟨ht, hz⟩, L.alg.ne_zero _ _ hz⟩,
    ⟨⟨⟨⟨⟨a0, d0⟩, hk, L.pow.int_defined _ _ (mul_ne_zero a0 (inv_ne_zero d0))⟩, ⟨ht, A0, FT⟩, hk, L.pow.shift_defined _ _ _ hn⟩, ⟨ht, B0, FT⟩, hk,
      L.pow.shift_defined _ _ _ hz⟩, ⟨d0, hs, s0, FnDeriv.sec L.fn hs rfl⟩, hk, L.pow.shift_defined _ _ _ m1⟩, ?_, ?_⟩
  · rw [← r2]
    generalize n + ((-j : ℤ) : 𝕜) = r
    generalize I.fn .sec (e + f * x) = u at *
    generalize I.tan (e + f * x) = v at *
    obtain ⟨A, hA⟩ : ∃ A, A = a + b * v := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = a + -1 * b * v := ⟨_, rfl⟩
    rw [← hA] at A0 ⊢
    rw [← hB] at B0 ⊢
    linear_combination (norm := (field_simp; ring)) (-2 * r * f * v / (A * B)) * h1 - (r * f * (b * (1 + v ^ 2) + 2 * v * (a - b * v)) / (A * B)) * hA -
      (r * f * (-(b * (1 + v ^ 2)) + 2 * v * A) / (A * B)) * hB
  · rw [L.pow.pow_add_int _ _ _ A0, L.pow.pow_add_int _ _ _ B0, L.pow.pow_add_int _ _ _ D0, m2, L.pow.pow_int]
    have key : (a * d⁻¹) ^ (2 * j) * (a + b * I.tan (e + f * x)) ^ (-j) * (a + -1 * b * I.tan (e + f * x)) ^ (-j) = (d * I.fn .sec (e + f * x)) ^ (-(2 * j)) := by
      have hAB : (a + b * I.tan (e + f * x)) * (a + -1 * b * I.tan (e + f * x)) = (a * d⁻¹) ^ 2 * (d * I.fn .sec (e + f * x)) ^ 2 := by
        rw [mul_pow d, q]
        linear_combination (norm := (field_simp; ring)) (-I.tan (e + f * x) ^ 2) * h1
      have X0 := mul_ne_zero a0 (inv_ne_zero d0)
      generalize a * d⁻¹ = X at *
      generalize (d * I.fn .sec (e + f * x)) = Y at *
      rw [mul_assoc, ← mul_zpow, hAB, zpow_neg, zpow_neg, zpow_mul, zpow_mul, mul_zpow (X ^ (2 : ℕ)), zpow_ofNat, zpow_ofNat, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero j (pow_ne_zero 2 X0)), one_mul]
    have z1 := zpow_ne_zero (2 * j) (mul_ne_zero a0 (inv_ne_zero d0))
    have z2 := zpow_ne_zero (-j) A0
    have z3 := zpow_ne_zero (-j) B0
    have p1 := L.alg.ne_zero _ _ hm
    have p2 := L.alg.ne_zero _ _ hz
    rw [← key, zpow_neg_one]
    generalize (a * d⁻¹) ^ (2 * j) = Z1 at *
    generalize (a + b * I.tan (e + f * x)) ^ (-j) = Z2 at *
    generalize (a + -1 * b * I.tan (e + f * x)) ^ (-j) = Z3 at *
    generalize P.pow (a + b * I.tan (e + f * x)) n = pA at *
    generalize P.pow (a + -1 * b * I.tan (e + f * x)) n = pB at *
    generalize P.pow (d * I.fn .sec (e + f * x)) m = pD at *
    field_simp

theorem rule7_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule7_offCut.conditions rule7_offCut.body rule7_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule7_offCut] at hc hF
  obtain rfl := List.mem_singleton.1 he
  have hd := hF.mono fun v hv => (show (Interp.complex.withExt E).tanDefined (env "e" + env "f" * v) by tauto)
  exact ⟨hd.mono fun v hv => by slope_values [rule7_offCut]; tauto,
    (((varies_tangent (E := E) (a := env "e") (show env "f" ≠ 0 by tauto) hd).const_mul (show -1 * env "b" ≠ 0 from mul_ne_zero (by norm_num) (by tauto))).const_add (env "a")).congr fun v => by slope_values [rule7_offCut]⟩

theorem rule7_offCut_v2fractional_complex : CRule.HoldsFX rule7_offCut.heads rule7_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule7_offCut.heads]) rule7_offCut_cut (.inl rfl)
    fun E => rule7_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule7_offCut]))

end OSR.Rubi.S4_3_1_2
