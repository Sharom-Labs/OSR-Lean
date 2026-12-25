module

public import OSR.Toolkit.QuadraticPartialFractions
public import OSR.Rubi.C4.S4_3_9.Stated2
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.3.9: partial fractions over the roots of a quadratic, for ℝ and ℂ -/

namespace OSR.Rubi.S4_3_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule5_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  have hy : P.powDefined (I.tan (d + e * x)) n := by tauto
  have h2 := L.pow_two_mul hy
  rw [h2] at hF ⊢
  generalize P.pow (I.tan (d + e * x)) n = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · rw [one_mul]; linear_combination h

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_linear (Laws.realWith E)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_linear (Laws.complexWith E)⟩

theorem rule6_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  have hy : P.powDefined (I.fn .cot (d + e * x)) n := by tauto
  have h2 := L.pow_two_mul hy
  rw [h2] at hF ⊢
  generalize P.pow (I.fn .cot (d + e * x)) n = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · rw [one_mul]; linear_combination h

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_linear (Laws.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_linear (Laws.complexWith E)⟩

theorem rule31_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  obtain ⟨⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  generalize I.tan (d + e * x) = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions_linear A B hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · linear_combination h

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_linear (Laws.realWith E)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_linear (Laws.complexWith E)⟩

theorem rule32_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  obtain ⟨⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  generalize I.fn .cot (d + e * x) = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions_linear A B hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · linear_combination h

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_linear (Laws.realWith E)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_linear (Laws.complexWith E)⟩

end OSR.Rubi.S4_3_9
