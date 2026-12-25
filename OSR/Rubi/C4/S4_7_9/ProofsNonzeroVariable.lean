module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Rubi.C4.S4_7_9.StatedNonzeroVariable
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.IsolatedSumZeros
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.7.9: a quotient with a denominator x -/

namespace OSR.Rubi.S4_7_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule83_nonzero_variable_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule83_nonzero_variable.conditions rule83_nonzero_variable.body rule83_nonzero_variable.excluded := by
  intro env hcs t hF e he
  have hc := L.conds_of hcs
  simp only [rule83_nonzero_variable] at hc
  slope_values [rule83_nonzero_variable] at hc
  obtain rfl := List.mem_singleton.1 he
  have h : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
    rcases eq_or_ne t 0 with rfl | h
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds h)
  exact h.mono fun v hv => ⟨trivial, by simpa [evalF] using hv⟩

theorem rule83_nonzero_variable_reduction {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule83_nonzero_variable.conditions (away rule83_nonzero_variable.body rule83_nonzero_variable.excluded) rule83_nonzero_variable.result [] := by
  refine L.reduction (derivative% rule83_nonzero_variable) rfl (by decide) fun env hc x hF => ?_
  simp only [rule83_nonzero_variable, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d at *
  obtain ⟨h1, a0, d0⟩ := hc
  obtain ⟨hW, x0⟩ := hF
  have W0 := (pow_ne_zero_iff two_ne_zero).1 hW
  have eW : d * x * I.sin (a * x) + c * I.cos (a * x) = c * I.cos (a * x) + d * x * I.sin (a * x) := add_comm _ _
  rw [eW]
  obtain ⟨W, w1⟩ : ∃ W, W = c * I.cos (a * x) + d * x * I.sin (a * x) := ⟨_, rfl⟩
  rw [← w1] at W0 ⊢
  refine ⟨⟨mul_ne_zero (pow_ne_zero 2 d0) x0, mul_ne_zero (mul_ne_zero (mul_ne_zero a0 d0) x0) W0⟩, ?_⟩
  linear_combination (norm := (field_simp; ring)) (-I.cos (a * x) / (a * d ^ 2 * x ^ 2 * W) - I.cos (a * x) * I.sin (a * x) / (a * d * x * W ^ 2)) * h1 - (1 / (d ^ 2 * x ^ 2 * W)) * w1

theorem rule83_nonzero_variable_v2fractional_real : CRule.HoldsFX rule83_nonzero_variable.heads rule83_nonzero_variable .real :=
  ⟨by simp [Supported, rule83_nonzero_variable.heads], fun E _ => ⟨rule83_nonzero_variable_isolated (Laws.realWith E), (rule83_nonzero_variable_reduction (Laws.realWith E)).noIntegrals⟩⟩

theorem rule83_nonzero_variable_v2fractional_complex : CRule.HoldsFX rule83_nonzero_variable.heads rule83_nonzero_variable .complex :=
  ⟨by simp [Supported, rule83_nonzero_variable.heads], fun E _ => ⟨rule83_nonzero_variable_isolated (Laws.complexWith E), (rule83_nonzero_variable_reduction (Laws.complexWith E)).noIntegrals⟩⟩

end OSR.Rubi.S4_7_9
