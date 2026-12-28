module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedPolynomialAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules006To080
import OSR.FractionalPower.PrincipalValues.Transfer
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

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rubi01_04_01Rule008FunctionTimesLinearPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule008FunctionTimesLinearPowerRewriting.heads rubi01_04_01Rule008FunctionTimesLinearPowerRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_04_01Rule008FunctionTimesLinearPowerRewriting])
    (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule008FunctionTimesLinearPowerRewriting.heads]) fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_04_01Rule008FunctionTimesLinearPowerRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize ha : env "a" = a, hb : env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨u0, H0, H1⟩ := hF.self_of_nhds
  have hx := L.pow.ne_zero _ _ H0
  refine ⟨fun e he => ?_, fun hcut => ?_⟩
  · simp only [List.mem_singleton] at he
    subst he
    refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_polynomial (p := C b * X + C a) (by rw [natDegree_linear hc]; decide) t).congr fun v => ?_⟩
    all_goals simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, ha, hb]
    try (simp <;> ring)
  have cx := hcut _ (.head _)
  simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, ha, hb] at cx
  have sX := HasLogarithmicDerivativeAt.of_deriv (f := fun v : ℂ => a + b * v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have dX : ∀ s, (PowerExtension.complexWithHeads E).powDefined (a + b * t) s := fun s => .inl cx
  have hC0 := L.hasDerivAt_pow_div_pow_eq_zero (sX.pow L H0) (sX) H1 (dX (n * p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (n * p))

  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _
  · repeat' apply And.intro
    all_goals first | trivial | exact H0 | exact H1 | exact dX _ | exact nX
  · rw [mul_left_comm, mul_assoc, inv_mul_cancel₀ nX, mul_one]

theorem rubi01_04_01Rule008FunctionTimesLinearPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule008FunctionTimesLinearPowerRewritingCorrected.heads rubi01_04_01Rule008FunctionTimesLinearPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule008FunctionTimesLinearPowerRewritingCorrected.heads], fun E hE => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule008FunctionTimesLinearPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize ha : env "a" = a, hb : env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨u0, H0, H1⟩ := hF.self_of_nhds
  have hx := L.pow.ne_zero _ _ H0
  have sX := HasLogarithmicDerivativeAt.of_deriv (f := fun v : ℝ => a + b * v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have dX : ∀ s, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (a + b * t)) s := fun s => pow_defined_abs (E := E) hx s
  have hC0 := L.hasDerivAt_pow_div_pow_eq_zero (sX.pow L H0) (sX.abs E) H1 (dX (n * p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (n * p))
  have aX : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs u := abs_defined_real E
  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _ | exact aX _
  · repeat' apply And.intro
    all_goals first | trivial | exact H0 | exact H1 | exact dX _ | exact aX _ | exact nX
  · rw [mul_left_comm, mul_assoc, inv_mul_cancel₀ nX, mul_one]

theorem rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewriting.heads rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewriting])
    (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewriting.heads]) fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize ha : env "a" = a, hb : env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨u0, H0, H1⟩ := hF.self_of_nhds
  have hx := L.pow.ne_zero _ _ H0
  refine ⟨fun e he => ?_, fun hcut => ?_⟩
  · simp only [List.mem_singleton] at he
    subst he
    refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_polynomial (p := C b * X ^ 2 + C 0 * X + C a) (by rw [natDegree_quadratic hc]; decide) t).congr fun v => ?_⟩
    all_goals simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, ha, hb]
    try (simp <;> ring)
  have cx := hcut _ (.head _)
  simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, ha, hb] at cx
  have sX := HasLogarithmicDerivativeAt.of_deriv (f := fun v : ℂ => a + b * v ^ 2) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have dX : ∀ s, (PowerExtension.complexWithHeads E).powDefined (a + b * t ^ 2) s := fun s => .inl cx
  have hC0 := L.hasDerivAt_pow_div_pow_eq_zero (sX.pow L H0) (sX) H1 (dX (n * p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (n * p))

  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _
  · repeat' apply And.intro
    all_goals first | trivial | exact H0 | exact H1 | exact dX _ | exact nX
  · rw [mul_left_comm, mul_assoc, inv_mul_cancel₀ nX, mul_one]

theorem rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewritingCorrected.heads rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewritingCorrected.heads], fun E hE => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize ha : env "a" = a, hb : env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨u0, H0, H1⟩ := hF.self_of_nhds
  have hx := L.pow.ne_zero _ _ H0
  have sX := HasLogarithmicDerivativeAt.of_deriv (f := fun v : ℝ => a + b * v ^ 2) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have dX : ∀ s, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (a + b * t ^ 2)) s := fun s => pow_defined_abs (E := E) hx s
  have hC0 := L.hasDerivAt_pow_div_pow_eq_zero (sX.pow L H0) (sX.abs E) H1 (dX (n * p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (n * p))
  have aX : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs u := abs_defined_real E
  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _ | exact aX _
  · repeat' apply And.intro
    all_goals first | trivial | exact H0 | exact H1 | exact dX _ | exact aX _ | exact nX
  · rw [mul_left_comm, mul_assoc, inv_mul_cancel₀ nX, mul_one]

end OSR.Rubi
