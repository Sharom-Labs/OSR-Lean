module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedPolynomialAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules006To020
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

/-! # Rubi section 1.3.3: polynomials whose factors have powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.heads rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting])
    (by simp [AllHeadsHaveMeaning, rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.heads, isPolynomial, polynomialDegree]) fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hX := hE polynomialDegree (by simp [rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.heads]) _ rfl
  have hP := hE isPolynomial (by simp [rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.heads]) _ rfl
  simp only [rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "p" = p, env "r" = r at *
  obtain ⟨⟨s1, h1⟩, r1, r2, ⟨hk, K, hK⟩, ⟨_, e0⟩, c1⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  simp only [hdf, true_and, and_true] at hF ⊢
  obtain ⟨⟨H0, H1⟩, u0⟩ := hF.self_of_nhds
  have UN := L.pow.ne_zero _ _ H1
  have hz := right_ne_zero_of_mul UN
  have hx := L.pow.ne_zero _ _ H0
  generalize hq : p + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = q at *
  have he : q = p + -1 * (K : ℂ) := by rw [← hq, hK]
  refine ⟨fun e he => ?_, fun hcut => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨.of_forall fun v => trivial, (HasNonzeroDerivativeNear.var t).congr fun v => by simp only [exprValue, Function.update_self]⟩
    · exact ⟨.of_forall fun v => ⟨⟨trivial, trivial⟩, by simpa only [evalArguments, eval, exprValue, assignmentWithIntegrals, evalArgumentsWithPowers, evalWithPowers, Function.update_self] using hdf v⟩,
        (IsPolynomialFunction.hasNonzeroDerivativeNear hX hf c1 t).congr fun v => by simp only [exprValue, assignmentWithIntegrals, evalArgumentsWithPowers, evalWithPowers, Function.update_self]⟩
  have cx := hcut _ (.head _)
  have cz := hcut _ (.tail _ (.head _))
  simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at cx cz
  have sX := HasLogarithmicDerivativeAt.of_deriv (f := fun v : ℂ => v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Px" [v]) (t := t) (IsPolynomialFunction.differentiableAt hf t).hasDerivAt hz
  have sU := (sX.pow L H0).mul sZ
  have dX : ∀ s, (PowerExtension.complexWithHeads E).powDefined (t) s := fun s => .inl cx
  have dZ : ∀ s, (PowerExtension.complexWithHeads E).powDefined ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Px" [t]) s := fun s => .inl cz
  have H2 := (L.pow_exponent_split he H1).1
  have hC0 := L.hasDerivAt_pow_div_pow_mul_pow_eq_zero (sX) sU (sZ) (dX (r * q)) H2 (dZ q) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (r * q))
  have nZ := L.alg.ne_zero _ _ (dZ q)

  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _ | exact dZ _
  · repeat' apply And.intro
    all_goals first | trivial | exact hk | exact H0 | exact H2 | exact dX _ | exact dZ _ | exact mul_ne_zero nX nZ
  · linear_combination ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Fx" [t]) * L.power_from_power he rfl H1 H0 (dX _) (dZ p)

theorem rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingCorrected.heads rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingCorrected.heads, isPolynomial], fun E hE => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
  have hP := hE isPolynomial (by simp [rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingCorrected.heads]) _ rfl
  simp only [rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "p" = p, env "r" = r at *
  obtain ⟨s1, h1⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  simp only [hdf, true_and, and_true] at hF ⊢
  obtain ⟨⟨H0, H1⟩, u0⟩ := hF.self_of_nhds
  have UN := L.pow.ne_zero _ _ H1
  have hz := right_ne_zero_of_mul UN
  have hx := L.pow.ne_zero _ _ H0
  have sX := HasLogarithmicDerivativeAt.of_deriv (f := fun v : ℝ => v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "Px" [v]) (t := t) (IsPolynomialFunction.differentiableAt hf t).hasDerivAt hz
  have sU := (sX.pow L H0).mul sZ
  have dX : ∀ s, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (t)) s := fun s => pow_defined_abs (E := E) hx s
  have dZ : ∀ s, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Px" [t])) s := fun s => pow_defined_abs (E := E) hz s
  have H2 := H1
  have hC0 := L.hasDerivAt_pow_div_pow_mul_pow_eq_zero (sX.abs E) sU (sZ.abs E) (dX (p * r)) H2 (dZ p) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (p * r))
  have nZ := L.alg.ne_zero _ _ (dZ p)
  have aX : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs u := abs_defined_real E
  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _ | exact dZ _ | exact aX _
  · repeat' apply And.intro
    all_goals first | trivial | exact H0 | exact H2 | exact dX _ | exact dZ _ | exact aX _ | exact mul_ne_zero nX nZ
  · rw [mul_assoc, inv_mul_cancel_left₀ (mul_ne_zero nX nZ)]

end OSR.Rubi
