module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedPolynomialAbsoluteValues
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.PolynomialReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.4.3: a power of x taken out, with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected.heads rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected.heads], fun E hE => ⟨?_, ?_⟩⟩
  · refine (PolynomialLawsNearPoint.realWithHeads E).excluded_point_isolated fun env hc x hN => ?_
    simp only [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hN ⊢
    generalize env "c" = c, env "d" = d, env "n" = n, env "q" = q at *
    obtain ⟨⟨k, rfl⟩, hn⟩ := hc
    have h1 := hN.mono fun _ h => h.1.2
    have h3 := h1.mono fun _ h => h.1
    by_cases hd : d = 0
    · subst hd
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with y hy
      refine ⟨hy.1, ?_⟩
      simpa using (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hy.2
    · filter_upwards [h1.filter_mono nhdsWithin_le_nhds, (PolynomialLawsNearPoint.realWithHeads E).eventually_ne_zero_pow c (b := -1 * d)
        (mul_ne_zero (neg_ne_zero.2 one_ne_zero) hd) hn h3.self_of_nhds] with y hy h2 using ⟨hy.1, h2⟩
  · have L := InterpretationLaws.realWithHeads E
    refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    have h0 := L.excludedExpressionsNonzero_of_definedWithPowers_undefinedAtZerosOf _ _ _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)
    have e0 : exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" t) (undefinedAtZerosOf rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected.body rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected.excluded) =
        exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" t) rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected.body := by
      rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_excludedExpressionsNonzero]
    refine (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans e0.symm⟩ : _ ∧ _ ∧ _ ∧ _ = exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" t) rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected.body → _) ?_
    clear e0 hF
    simp only [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingCorrected, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc h0 ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "nn" = nn, env "p" = p, env "q" = q at *
    obtain ⟨⟨k, rfl⟩, hn⟩ := hc
    obtain ⟨⟨⟨H1, h1, H2⟩, h3, H3⟩, h4⟩ := h0
    replace h4 := h4.2
    have ex := L.pow.ne_zero _ _ H1
    have hx := right_ne_zero_of_mul ex
    have h5 := L.pow.ne_zero _ _ H2
    have p1 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 2 0 0 (e := 2 * n) h1 h1 (by push_cast; ring)
    have e1 : (PowerExtension.realWithHeads E).pow t (2 * n) = (PowerExtension.realWithHeads E).pow t n ^ 2 := by
      rw [p1.2, zpow_zero, zpow_zero, mul_one, mul_one]
      exact zpow_ofNat _ 2
    have sX := HasLogarithmicDerivativeAt.of_deriv (f := fun v : ℝ => v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
    have dX : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) m := pow_defined_abs (E := E) hx m
    have hC0 := L.hasDerivAt_pow_div_pow_eq_zero ((HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul ex) t).mul sX) (sX.abs E) H1 dX (by ring)
    have nX := L.alg.ne_zero _ _ dX
    have aX : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs u := abs_defined_real E
    rw [e1]
    generalize (PowerExtension.realWithHeads E).pow t n = X at *
    have e2 : c ^ 2 + -1 * d ^ 2 * X ^ 2 = (c + d * X) * (c + -1 * d * X) := by ring
    rw [e2]
    have p2 := L.pow_eq_of_zpow_eq (e := -1 * (k : ℝ)) (-k) (mul_ne_zero h5 h4) (by push_cast; ring) rfl
    have p3 := L.pow_eq_of_zpow_eq (e := -1 * (k : ℝ)) (-k) h4 (by push_cast; ring) rfl
    have p4 := L.pow_eq_of_zpow_eq (e := (k : ℝ)) k h5 rfl rfl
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

end OSR.Rubi
