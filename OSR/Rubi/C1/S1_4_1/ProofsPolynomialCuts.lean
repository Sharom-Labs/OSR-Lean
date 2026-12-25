module

public import OSR.Rubi.C1.S1_4_1.Stated4
public import OSR.Rubi.C1.S1_4_1.StatedPolynomialAbsoluteValues
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.PolynomialFactors
import OSR.Toolkit.PolynomialReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.4.1: powers of powers -/

namespace OSR.Rubi.S1_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex := by
  refine holdsFX_offCut_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rule8])
    (by simp [Supported, rule8.heads]) fun E hE env hc t hF => ?_
  have L := Laws.complexWith E
  simp only [rule8, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize ha : env "a" = a, hb : env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨u0, H0, H1⟩ := hF.self_of_nhds
  have hx := L.pow.ne_zero _ _ H0
  refine ⟨fun e he => ?_, fun hcut => ?_⟩
  · simp only [List.mem_singleton] at he
    subst he
    refine ⟨.of_forall fun v => ?_, (varies_polynomial (p := C b * X + C a) (by rw [natDegree_linear hc]; decide) t).congr fun v => ?_⟩
    all_goals simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, ha, hb]
    try (simp <;> ring)
  have cx := hcut _ (.head _)
  simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, ha, hb] at cx
  have sX := SlopeAt.of_deriv (f := fun v : ℂ => a + b * v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have dX : ∀ s, (PowerExt.complexWith E).powDefined (a + b * t) s := fun s => .inl cx
  have hC0 := L.deriv_ratio (sX.pow L H0) (sX) H1 (dX (n * p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (n * p))

  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _
  · repeat' apply And.intro
    all_goals first | trivial | exact H0 | exact H1 | exact dX _ | exact nX
  · rw [mul_left_comm, mul_assoc, inv_mul_cancel₀ nX, mul_one]

theorem rule8_corrected_v2fractional_real : CRule.HoldsFX rule8_corrected.heads rule8_corrected .real := by
  refine ⟨by simp [Supported, rule8_corrected.heads], fun E hE => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_deriv (by decide) fun env hc t hF => ?_
  simp only [rule8_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize ha : env "a" = a, hb : env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨u0, H0, H1⟩ := hF.self_of_nhds
  have hx := L.pow.ne_zero _ _ H0
  have sX := SlopeAt.of_deriv (f := fun v : ℝ => a + b * v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have dX : ∀ s, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (a + b * t)) s := fun s => powDefined_abs (E := E) hx s
  have hC0 := L.deriv_ratio (sX.pow L H0) (sX.abs E) H1 (dX (n * p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (n * p))
  have aX : ∀ u, (Interp.real.withExt E).fnDefined .abs u := absDefined_real E
  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _ | exact aX _
  · repeat' apply And.intro
    all_goals first | trivial | exact H0 | exact H1 | exact dX _ | exact aX _ | exact nX
  · rw [mul_left_comm, mul_assoc, inv_mul_cancel₀ nX, mul_one]

theorem rule80_v2fractional_complex : CRule.HoldsFX rule80.heads rule80 .complex := by
  refine holdsFX_offCut_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rule80])
    (by simp [Supported, rule80.heads]) fun E hE env hc t hF => ?_
  have L := Laws.complexWith E
  simp only [rule80, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize ha : env "a" = a, hb : env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨u0, H0, H1⟩ := hF.self_of_nhds
  have hx := L.pow.ne_zero _ _ H0
  refine ⟨fun e he => ?_, fun hcut => ?_⟩
  · simp only [List.mem_singleton] at he
    subst he
    refine ⟨.of_forall fun v => ?_, (varies_polynomial (p := C b * X ^ 2 + C 0 * X + C a) (by rw [natDegree_quadratic hc]; decide) t).congr fun v => ?_⟩
    all_goals simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, ha, hb]
    try (simp <;> ring)
  have cx := hcut _ (.head _)
  simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, ha, hb] at cx
  have sX := SlopeAt.of_deriv (f := fun v : ℂ => a + b * v ^ 2) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have dX : ∀ s, (PowerExt.complexWith E).powDefined (a + b * t ^ 2) s := fun s => .inl cx
  have hC0 := L.deriv_ratio (sX.pow L H0) (sX) H1 (dX (n * p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (n * p))

  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _
  · repeat' apply And.intro
    all_goals first | trivial | exact H0 | exact H1 | exact dX _ | exact nX
  · rw [mul_left_comm, mul_assoc, inv_mul_cancel₀ nX, mul_one]

theorem rule80_corrected_v2fractional_real : CRule.HoldsFX rule80_corrected.heads rule80_corrected .real := by
  refine ⟨by simp [Supported, rule80_corrected.heads], fun E hE => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_deriv (by decide) fun env hc t hF => ?_
  simp only [rule80_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize ha : env "a" = a, hb : env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨u0, H0, H1⟩ := hF.self_of_nhds
  have hx := L.pow.ne_zero _ _ H0
  have sX := SlopeAt.of_deriv (f := fun v : ℝ => a + b * v ^ 2) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have dX : ∀ s, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (a + b * t ^ 2)) s := fun s => powDefined_abs (E := E) hx s
  have hC0 := L.deriv_ratio (sX.pow L H0) (sX.abs E) H1 (dX (n * p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (n * p))
  have aX : ∀ u, (Interp.real.withExt E).fnDefined .abs u := absDefined_real E
  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _ | exact aX _
  · repeat' apply And.intro
    all_goals first | trivial | exact H0 | exact H1 | exact dX _ | exact aX _ | exact nX
  · rw [mul_left_comm, mul_assoc, inv_mul_cancel₀ nX, mul_one]

end OSR.Rubi.S1_4_1
