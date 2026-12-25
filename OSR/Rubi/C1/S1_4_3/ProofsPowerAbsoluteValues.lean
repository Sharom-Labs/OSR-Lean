module

public import OSR.Rubi.C1.S1_4_3.StatedPolynomialAbsoluteValues
public import OSR.Toolkit.FactorSlope
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LocallyConstantPowers
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.LogarithmicDerivative
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolynomialReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.4.3: a power of x taken out, with absolute values -/

namespace OSR.Rubi.S1_4_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rule61_corrected_v2fractional_real : CRule.HoldsFX rule61_corrected.heads rule61_corrected .real := by
  refine ⟨by simp [Supported, rule61_corrected.heads], fun E hE => ⟨?_, ?_⟩⟩
  · refine (PolyLaws.realWith E).isolated fun env hc x hN => ?_
    simp only [rule61_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hN ⊢
    generalize env "c" = c, env "d" = d, env "n" = n, env "q" = q at *
    obtain ⟨⟨k, rfl⟩, hn⟩ := hc
    have h1 := hN.mono fun _ h => h.1.2
    have h3 := h1.mono fun _ h => h.1
    by_cases hd : d = 0
    · subst hd
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with y hy
      refine ⟨hy.1, ?_⟩
      simpa using (Laws.realWith E).pow.ne_zero _ _ hy.2
    · filter_upwards [h1.filter_mono nhdsWithin_le_nhds, (PolyLaws.realWith E).eventually_ne_zero_pow c (b := -1 * d)
        (mul_ne_zero (neg_ne_zero.2 one_ne_zero) hd) hn h3.self_of_nhds] with y hy h2 using ⟨hy.1, h2⟩
  · have L := Laws.realWith E
    refine L.reduction_deriv (by decide) fun env hc t hF => ?_
    have h0 := L.read_away _ _ _ ((L.read _ _).2.2 hF.self_of_nhds)
    have e0 : val (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" t) (away rule61_corrected.body rule61_corrected.excluded) =
        val (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" t) rule61_corrected.body := by
      rw [← (L.read _ _).1, ← (L.read _ _).1, evalF_away]
    refine (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans e0.symm⟩ : _ ∧ _ ∧ _ ∧ _ = val (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" t) rule61_corrected.body → _) ?_
    clear e0 hF
    simp only [rule61_corrected, Away, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc h0 ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "nn" = nn, env "p" = p, env "q" = q at *
    obtain ⟨⟨k, rfl⟩, hn⟩ := hc
    obtain ⟨⟨⟨H1, h1, H2⟩, h3, H3⟩, h4⟩ := h0
    replace h4 := h4.2
    have ex := L.pow.ne_zero _ _ H1
    have hx := right_ne_zero_of_mul ex
    have h5 := L.pow.ne_zero _ _ H2
    have p1 := L.alg.combo L.pow 2 0 0 (e := 2 * n) h1 h1 (by push_cast; ring)
    have e1 : (PowerExt.realWith E).pow t (2 * n) = (PowerExt.realWith E).pow t n ^ 2 := by
      rw [p1.2, zpow_zero, zpow_zero, mul_one, mul_one]
      exact zpow_ofNat _ 2
    have sX := SlopeAt.of_deriv (f := fun v : ℝ => v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
    have dX : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) m := powDefined_abs (E := E) hx m
    have hC0 := L.deriv_ratio ((SlopeAt.const (left_ne_zero_of_mul ex) t).mul sX) (sX.abs E) H1 dX (by ring)
    have nX := L.alg.ne_zero _ _ dX
    have aX : ∀ u, (Interp.real.withExt E).fnDefined .abs u := absDefined_real E
    rw [e1]
    generalize (PowerExt.realWith E).pow t n = X at *
    have e2 : c ^ 2 + -1 * d ^ 2 * X ^ 2 = (c + d * X) * (c + -1 * d * X) := by ring
    rw [e2]
    have p2 := L.int_pow (e := -1 * (k : ℝ)) (-k) (mul_ne_zero h5 h4) (by push_cast; ring) rfl
    have p3 := L.int_pow (e := -1 * (k : ℝ)) (-k) h4 (by push_cast; ring) rfl
    have p4 := L.int_pow (e := (k : ℝ)) k h5 rfl rfl
    have h6 := zpow_ne_zero (-k) h4
    have h7 := zpow_ne_zero k h5
    rw [p2.2, p3.2, p4.2, mul_zpow, zpow_neg (c + d * X)]
    refine ⟨?_, ?_, hC0, ?_⟩
    · repeat' apply And.intro
      all_goals first | trivial | exact aX _ | exact dX | exact h1 | exact p1.1 | exact p2.1 | exact p3.1 | exact H3 | exact h3 | exact mul_ne_zero (inv_ne_zero h7) h6
    · repeat' apply And.intro
      all_goals first | trivial | exact aX _ | exact dX | exact H1 | exact nX
    · generalize (c + -1 * d * X) ^ (-k) = B at *
      generalize (c + d * X) ^ k = A at *
      field_simp

end OSR.Rubi.S1_4_3
