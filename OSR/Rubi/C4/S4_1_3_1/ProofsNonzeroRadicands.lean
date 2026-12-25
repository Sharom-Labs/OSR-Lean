module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Rubi.C4.S4_1_3_1.StatedNonzeroRadicands
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.HalfPowerDerivatives
public import OSR.Toolkit.IntegerPowerShift
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.3.1: reductions with a square root of a + b sin(e + f x) -/

namespace OSR.Rubi.S4_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule14_nonzero_radicand_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule14_nonzero_radicand.conditions rule14_nonzero_radicand.body rule14_nonzero_radicand.excluded := by
  refine excludedIsolatedF_sine_sum (c := "a") (d := "b") (a := "e") (b := "f") L.fn (by decide) (by decide) (by decide) (by decide) fun env hc => ?_
  replace hc := L.conds_of hc
  slope_values [rule14_nonzero_radicand] at hc
  obtain ⟨h2, hc⟩ := hc
  have a0 : env "a" ≠ 0 := by tauto
  refine ⟨fun h => a0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h] at h2; linear_combination h2)), by tauto⟩

theorem rule14_nonzero_radicand_reduction {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14_nonzero_radicand.conditions (away rule14_nonzero_radicand.body rule14_nonzero_radicand.excluded) rule14_nonzero_radicand.result rule14_nonzero_radicand.integrals := by
  refine L.reduction (derivative% rule14_nonzero_radicand) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14_nonzero_radicand, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨h2, h3, a0, k0, f0, d0⟩ := hc
  obtain ⟨⟨hA, hX⟩, w0⟩ := hF
  have b0 : b ≠ 0 := fun hb => a0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [hb] at h2; linear_combination h2))
  have q := L.fn.sq (e + f * x)
  have hr := L.root_sq _ hA
  have r0 := L.root_ne hA w0
  have v0 := L.pow.ne_zero _ _ hX
  have hX1 : P.powDefined (c + d * I.sin (e + f * x)) (n + 1) := by simpa using L.pow.shift_defined _ _ 1 hX
  have eX1 : P.pow (c + d * I.sin (e + f * x)) (n + 1) = P.pow (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x)) := by
    simpa using L.pow.pow_add_int (c + d * I.sin (e + f * x)) n 1 v0
  rw [show n + 1 + -1 = n by ring, eX1]
  exact ⟨⟨⟨hX1, hA, mul_ne_zero (mul_ne_zero (mul_ne_zero d0 f0) k0) r0⟩, fun _ => w0⟩,
    sine_half_power_slope h2 b0 d0 f0 k0 r0 hr q h3⟩

theorem rule14_nonzero_radicand_v2fractional_real : CRule.HoldsFX rule14_nonzero_radicand.heads rule14_nonzero_radicand .real :=
  ⟨by simp [Supported, rule14_nonzero_radicand.heads], fun E _ => ⟨rule14_nonzero_radicand_isolated (Laws.realWith E), (rule14_nonzero_radicand_reduction (Laws.realWith E)).noIntegrals⟩⟩

theorem rule14_nonzero_radicand_v2fractional_complex : CRule.HoldsFX rule14_nonzero_radicand.heads rule14_nonzero_radicand .complex :=
  ⟨by simp [Supported, rule14_nonzero_radicand.heads], fun E _ => ⟨rule14_nonzero_radicand_isolated (Laws.complexWith E), (rule14_nonzero_radicand_reduction (Laws.complexWith E)).noIntegrals⟩⟩

theorem rule16_nonzero_radicand_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule16_nonzero_radicand.conditions rule16_nonzero_radicand.body rule16_nonzero_radicand.excluded := by
  refine excludedIsolatedF_sine_sum (c := "a") (d := "b") (a := "e") (b := "f") L.fn (by decide) (by decide) (by decide) (by decide) fun env hc => ?_
  replace hc := L.conds_of hc
  slope_values [rule16_nonzero_radicand] at hc
  obtain ⟨h2, hc⟩ := hc
  have a0 : env "a" ≠ 0 := by tauto
  refine ⟨fun h => a0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h] at h2; linear_combination h2)), by tauto⟩

theorem rule16_nonzero_radicand_reduction {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16_nonzero_radicand.conditions (away rule16_nonzero_radicand.body rule16_nonzero_radicand.excluded) rule16_nonzero_radicand.result rule16_nonzero_radicand.integrals := by
  refine L.reduction (derivative% rule16_nonzero_radicand) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16_nonzero_radicand, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨h2, a0, k0, f0, d0⟩ := hc
  obtain ⟨⟨hA, hX⟩, w0⟩ := hF
  have b0 : b ≠ 0 := fun hb => a0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [hb] at h2; linear_combination h2))
  have q := L.fn.sq (e + f * x)
  have hr := L.root_sq _ hA
  have r0 := L.root_ne hA w0
  have v0 := L.pow.ne_zero _ _ hX
  have hX1 : P.powDefined (c + d * I.sin (e + f * x)) (n + 1) := by simpa using L.pow.shift_defined _ _ 1 hX
  have eX1 : P.pow (c + d * I.sin (e + f * x)) (n + 1) = P.pow (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x)) := by
    simpa using L.pow.pow_add_int (c + d * I.sin (e + f * x)) n 1 v0
  rw [show n + 1 + -1 = n by ring, eX1]
  refine ⟨⟨hA, hX⟩, ⟨⟨⟨hX1, hA, mul_ne_zero (mul_ne_zero (mul_ne_zero d0 f0) k0) r0⟩, mul_ne_zero (mul_ne_zero b0 d0) k0⟩, fun _ => w0⟩, ?_⟩
  rw [sine_half_power_slope (A := B * (b * c + -1 * 2 * a * d * (n + 1)) * (b * d * (2 * n + 3))⁻¹) h2 b0 d0 f0 k0 r0 hr q (by field_simp; ring)]
  generalize 2 * n + 3 = k at *
  field_simp
  ring

theorem rule16_nonzero_radicand_v2fractional_real : CRule.HoldsFX rule16_nonzero_radicand.heads rule16_nonzero_radicand .real :=
  ⟨by simp [Supported, rule16_nonzero_radicand.heads], fun E _ => ⟨rule16_nonzero_radicand_isolated (Laws.realWith E), (rule16_nonzero_radicand_reduction (Laws.realWith E))⟩⟩

theorem rule16_nonzero_radicand_v2fractional_complex : CRule.HoldsFX rule16_nonzero_radicand.heads rule16_nonzero_radicand .complex :=
  ⟨by simp [Supported, rule16_nonzero_radicand.heads], fun E _ => ⟨rule16_nonzero_radicand_isolated (Laws.complexWith E), (rule16_nonzero_radicand_reduction (Laws.complexWith E))⟩⟩

end OSR.Rubi.S4_1_3_1
