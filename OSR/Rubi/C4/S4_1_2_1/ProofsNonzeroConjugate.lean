module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Rubi.C4.S4_1_2_1.StatedNonzeroConjugate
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

/-! # Rubi section 4.1.2.1: the conjugate a - b sin(e + f x) -/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule94_nonzero_conjugate_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule94_nonzero_conjugate.conditions rule94_nonzero_conjugate.body rule94_nonzero_conjugate.excluded := by
  intro env hcs t _ e he
  have hc := L.conds_of hcs
  slope_values [rule94_nonzero_conjugate] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.sine_sum_isolated (env "a") (env "e") (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) hc.2.1) (by tauto) t).mono fun v hv => ?_
  exact ⟨by simp [DefinedF], by simpa [evalF, rule94_nonzero_conjugate] using hv⟩

theorem rule94_nonzero_conjugate_reduction {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule94_nonzero_conjugate.conditions (away rule94_nonzero_conjugate.body rule94_nonzero_conjugate.excluded) rule94_nonzero_conjugate.result rule94_nonzero_conjugate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule94_nonzero_conjugate, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨M, rfl⟩, b0, f0⟩ := hc
  obtain ⟨⟨hA, hn⟩, hB⟩ := hF
  have A0 := L.pow.ne_zero _ _ hA
  have hX : a ^ 2 + -1 * b ^ 2 * I.sin (e + f * x) ^ 2 = (a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)) := by ring
  have X0 : (a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)) ≠ 0 := mul_ne_zero A0 hB
  rw [hX, show -1 * (M : 𝕜) = ((-M : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨⟨hn, L.pow.int_defined _ _ hB⟩, L.pow.int_defined _ _ X0, L.alg.ne_zero _ _ (L.pow.int_defined _ _ X0)⟩, ?_⟩
  simp only [L.pow.pow_int]
  have z1 := zpow_ne_zero M A0
  have z2 := zpow_ne_zero M hB
  rw [zpow_neg, zpow_neg, mul_zpow]
  generalize (a + b * I.sin (e + f * x)) ^ M = Z at *
  generalize (a + -1 * b * I.sin (e + f * x)) ^ M = Y at *
  generalize P.pow (d * I.sin (e + f * x)) n = X
  field_simp

theorem rule94_nonzero_conjugate_v2fractional_real : CRule.HoldsFX rule94_nonzero_conjugate.heads rule94_nonzero_conjugate .real :=
  ⟨by simp [Supported, rule94_nonzero_conjugate.heads], fun E _ => ⟨rule94_nonzero_conjugate_isolated (Laws.realWith E), rule94_nonzero_conjugate_reduction (Laws.realWith E)⟩⟩

theorem rule94_nonzero_conjugate_v2fractional_complex : CRule.HoldsFX rule94_nonzero_conjugate.heads rule94_nonzero_conjugate .complex :=
  ⟨by simp [Supported, rule94_nonzero_conjugate.heads], fun E _ => ⟨rule94_nonzero_conjugate_isolated (Laws.complexWith E), rule94_nonzero_conjugate_reduction (Laws.complexWith E)⟩⟩

end OSR.Rubi.S4_1_2_1
