module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Rubi.C4.S4_5_2_1.Stated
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

/-! # Rubi section 4.5.2.1: powers of a + b csc(e + f x) and c + d csc(e + f x) -/

namespace OSR.Rubi.S4_5_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs := by
  refine L.slope_subst hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl) (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rule9] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, ⟨j, hj⟩, h4, a0, b0, f0, -, c0, d0, -⟩ := hc
  obtain ⟨⟨hs, hX⟩, -, hY⟩ := hF
  have s0 := L.fn.csc_ne _ hs
  have hct := L.fn.cot_of _ s0
  have D1 := FnDeriv.cot L.fn hct rfl
  have D2 := FnDeriv.csc L.fn hs rfl
  have q := L.fn.sq (e + f * x)
  have ut : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -q
  have us : I.fn .csc (e + f * x) * I.sin (e + f * x) = 1 := by rw [L.fn.csc_eq, inv_mul_cancel₀ s0]
  have ts : I.fn .cot (e + f * x) * I.sin (e + f * x) = I.cos (e + f * x) := by
    rw [L.fn.cot_eq]
    field_simp
  have X0 := L.pow.ne_zero _ _ hX
  have Y0 := L.pow.ne_zero _ _ hY
  have rX := L.root_of_half _ _ (j + 1) hX (by push_cast; linear_combination hj)
  have rY := L.root_of_half _ _ (-j) hY (by push_cast; linear_combination h4 - hj)
  have RX := L.root_sq _ rX
  have RY := L.root_sq _ rY
  have RX0 := L.root_ne rX X0
  have RY0 := L.root_ne rY Y0
  have bd : b * d + a * c = 0 := mul_left_cancel₀ a0 (by linear_combination b * h1 + c * h2)
  have eX : P.pow (a + b * I.fn .csc (e + f * x)) m = I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)) ^ j := by
    rw [show m = 2⁻¹ + (j : 𝕜) by linear_combination hj, L.pow.pow_add_int _ _ _ X0, L.pow_half _ X0]
  have eY : P.pow (c + d * I.fn .csc (e + f * x)) n = I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) ^ (-j - 1) := by
    rw [show n = 2⁻¹ + ((-j - 1 : ℤ) : 𝕜) by push_cast; linear_combination h4 - hj, L.pow.pow_add_int _ _ _ Y0, L.pow_half _ Y0]
  have sX : b + a * I.sin (e + f * x) = I.sin (e + f * x) * (a + b * I.fn .csc (e + f * x)) := by linear_combination -b * us
  have sY : d + c * I.sin (e + f * x) = I.sin (e + f * x) * (c + d * I.fn .csc (e + f * x)) := by linear_combination -d * us
  have k1 : n + -1 * 2⁻¹ = ((-j - 1 : ℤ) : 𝕜) := by push_cast; linear_combination h4 - hj
  have k2 : m + n = ((0 : ℤ) : 𝕜) := by rw [h4]; norm_num
  have F0 := mul_ne_zero (L.alg.ne_zero _ _ hX) (L.alg.ne_zero _ _ hY)
  have hXY : (a + b * I.fn .csc (e + f * x)) * (c + d * I.fn .csc (e + f * x)) = -1 * a * c * I.fn .cot (e + f * x) ^ 2 := by
    linear_combination I.fn .csc (e + f * x) * h1 + I.fn .csc (e + f * x) ^ 2 * bd - a * c * ut
  have t0 : I.fn .cot (e + f * x) ≠ 0 := fun h => mul_ne_zero X0 Y0 (by rw [hXY, h]; ring)
  have e0 : I.sin (e + f * x) ^ j * I.sin (e + f * x) ^ (-j - 1) = I.fn .csc (e + f * x) := by
    rw [← zpow_add₀ s0, show j + (-j - 1) = -1 by ring, zpow_neg_one, L.fn.csc_eq]
  have m1 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  rw [hj, k1, k2, sX, sY]
  have p1 := L.pow.int_defined (I.sin (e + f * x) * (a + b * I.fn .csc (e + f * x))) j (mul_ne_zero s0 X0)
  have p2 := L.pow.int_defined (I.sin (e + f * x) * (c + d * I.fn .csc (e + f * x))) (-j - 1) (mul_ne_zero s0 Y0)
  have p3 := L.pow.int_defined (I.sin (e + f * x)) 0 s0
  refine ⟨⟨⟨p1, p2⟩, p3, L.alg.ne_zero _ _ p3⟩, ⟨⟨⟨⟨m1, a0⟩, c0⟩, hct, t0, D1⟩, ⟨f0, ⟨hs, X0, D2⟩, rX⟩, ⟨hs, Y0, D2⟩, rY⟩,
    quotient_pair_slope X0 Y0 t0 hXY ?_, ?_, .inl F0⟩
  · linear_combination (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f) * h1 -
      2 * I.fn .cot (e + f * x) * f * I.fn .csc (e + f * x) ^ 2 * bd + 2 * a * c * I.fn .cot (e + f * x) * f * ut
  · rw [eX, eY, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, zpow_zero, mul_zpow, mul_zpow, ← ts]
    generalize hA : (a + b * I.fn .csc (e + f * x)) ^ j = A
    generalize hB : (c + d * I.fn .csc (e + f * x)) ^ (-j - 1) = B
    generalize I.sin (e + f * x) ^ j = S1 at *
    generalize I.sin (e + f * x) ^ (-j - 1) = S2 at *
    generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = G at *
    generalize I.root (c + d * I.fn .csc (e + f * x)) 2 = H at *
    generalize I.fn .cot (e + f * x) = t at *
    generalize I.sin (e + f * x) = s at *
    generalize I.fn .csc (e + f * x) = u at *
    have key : G ^ 2 * H ^ 2 = -1 * a * c * t ^ 2 := by rw [RX, RY, hXY]
    linear_combination (norm := (field_simp; ring)) (-a * c * t ^ 2 * s * A * B / (G * H)) * e0 -
      a * c * t ^ 2 * A * B / (G * H) * us - A * B / (G * H) * key

theorem rule9_fractional_real : CRule.HoldsF rule9 .real := rule9_substF Laws.real openMaps_real

theorem rule9_fractional_complex : CRule.HoldsF rule9 .complex := rule9_substF Laws.complex openMaps_complex

end OSR.Rubi.S4_5_2_1
