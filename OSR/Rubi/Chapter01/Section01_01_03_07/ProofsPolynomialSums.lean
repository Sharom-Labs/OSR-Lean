module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules005To047
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules010To053
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialDivisionValues
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.PolynomialSums
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.3.7: results with a sum over coefficients or a remainder -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.conditions rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.body rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.result rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, ⟨-, e0⟩, -, e1⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  have h0 := fun hg => sum_denominators_ne_zero_of_finiteSum_defined hX hS (f := ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)
    (u := env "n" * env "p") hg e1
  replace h0 := h0 fun i hi => by
    simpa only [toInt_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, ne_eq] using hi
  have hcd := fun i : ℕ => (coefficient_head_eq_polynomial_coeff hC hf i rfl).1
  dsimp only [Heads.polynomialCoefficient] at hcd
  simp only [hdf] at hcd
  have key := exists_polynomial_of_sum_coefficients_div hC hX hS hf _ h0 (F := fun w => ⟨fun i => eval I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")])) (.pow (.var "x") (.var "i"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.var "i")) (.int 1)) (.int (-1)))), fun i => Defined I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")])) (.pow (.var "x") (.var "i"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.var "i")) (.int 1)) (.int (-1))))⟩) (fun w i hi => by
    simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_natCast, toInt_neg_one, Option.some.injEq, exists_eq_left', zpow_neg_one, Heads.polynomialCoefficient, hdf, hcd i, hi, zpow_natCast, not_lt.2 (Int.natCast_nonneg i), exists_const, and_self])
  obtain ⟨S, hS1, hS2⟩ := key
  simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, Heads.finiteSum, Heads.polynomialCoefficient, Heads.polynomialDegree] at hS1 hS2
  simp only [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨-, H1, H2⟩ := hF
  have he : ∃ v : 𝕜, (I.ext.bindDefined ⟨"rubi1", "Coeff"⟩ [⟨fun v => I.ext.fn "Pq" [v], fun _ => True⟩] [v] ∧
      ∃ n, I.toInt? v = some n ∧ (n < 0 → ¬x = 0)) ∧ ¬n * p + v + 1 = 0 :=
    ⟨((0 : ℕ) : 𝕜), ⟨hcd 0, 0, toInt_natCast I 0, fun h => absurd h (lt_irrefl _)⟩, h0 0 (Nat.zero_le _)⟩
  simp only [hdf, exists_const, true_and, toInt_neg_one, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left] at e0 hS1 ⊢
  simp only [hS1, e0, he, true_and, and_true]
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hy := ((L.pow.deriv x n H1).const_mul b).const_add a
  have hz := (L.pow.deriv _ p H2).comp x hy
  have hs := (hasDerivAt_id' x).mul (S.hasDerivAt x)
  have p1 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n)⁻¹) 1 (-1) H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have p2 := L.shift (v := a + b * P.pow x n) (e := p - 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n)⁻¹) 1 (-1) H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have p3 := L.shift (v := x) (e := n - 1) (r := P.pow x n * x⁻¹) 1 (-1) H1
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  refine ⟨_, hz.mul hs, hasDerivAt_const _ _, ⟨⟨H1, H2⟩, H1, p1.1⟩, ?_⟩
  simp only [Pi.mul_apply, Function.comp_apply, ← hS2 x, p1.2, p2.2, p3.2]
  field_simp
  ring

theorem rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum],
    fun E hE => rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum],
    fun E hE => rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.conditions rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.body rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.result rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, ⟨z, hz⟩, cn, ⟨ckd, K, hk⟩, c1, c2, c3⟩ := hc
  obtain ⟨N, hN⟩ : ∃ N : ℕ, z = N := ⟨z.toNat, (Int.toNat_of_nonneg (LP.lt_intCast 0 z (by simpa only [hz, Int.cast_zero] using cn)).le).symm⟩
  have hN0 : N ≠ 0 := by
    have := LP.lt_intCast 0 z (by simpa only [hz, Int.cast_zero] using cn)
    omega
  replace hN : env "n" = (N : 𝕜) := by rw [hz, hN, Int.cast_natCast]
  have hK : I.toInt? (I.ext.fn "k" [(N : 𝕜)] + 1) = some (K + 1) := by
    rw [← hN, hk]
    simpa using I.toInt?_cast (K + 1)
  rw [hN] at ckd
  have hB : env "b" ^ (K + 1) ≠ 0 := zpow_ne_zero _ c2
  have hzN : ((N : ℤ) < 0) = False := eq_false (not_lt.2 (Int.natCast_nonneg N))
  have hkb := L.pow_eq_of_zpow_eq (v := env "b") (e := I.ext.fn "k" [(N : 𝕜)] + 1) (r := env "b" ^ (K + 1)) (K + 1) c2
    (by rw [← hN, hk]; push_cast; ring) rfl
  have hNz : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, hq⟩ := hf
  have ev : ∀ v, I.ext.fn "Pq" [v] = q.eval v := fun v => (hq v).2
  have key := division_values hQ hR (f := ⟨fun v => eval I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))),
      fun v => Defined I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")])))⟩)
    (g := ⟨fun v => eval I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))),
      fun v => Defined I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))⟩)
    ⟨Polynomial.C (env "b" ^ (K + 1)) * q, fun v => by
      simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hN, hK, ckd, c2, hzN, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, hdf, ev, zpow_natCast,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, and_self]⟩
    ⟨Polynomial.C (env "a") + Polynomial.C (env "b") * Polynomial.X ^ N, fun v => by
      simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hN, c2, hzN, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, zpow_natCast, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, and_self]⟩
    ⟨0, by
      simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hN, c2, hzN, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, zpow_natCast, zero_pow hN0, mul_zero, add_zero]
      exact c1⟩
  obtain ⟨Q, R, k1, k2, k3⟩ := key
  have hR1 := derivative_value hD (f := ⟨fun v => v * R.eval v, fun _ => True⟩) (fun _ => trivial)
    ((hasDerivAt_id' x).mul (R.hasDerivAt x))
  replace k3 := k3 x
  simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.derivative, hN, hK, ckd, hdf, c2, hzN, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true] at k1 k2 k3 hR1
  simp only [rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hF ⊢
  simp only [hN, hdf, hK, ckd, c2, hzN, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true] at hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [k1, k2, hR1, true_and, and_true, exists_const]
  obtain ⟨H1, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hy := ((L.pow.deriv x (N : 𝕜) H1).const_mul b).const_add a
  have p1 := L.shift (v := a + b * P.pow x N) (e := p + 1) (r := P.pow (a + b * P.pow x N) p * (a + b * P.pow x N)) 1 1 H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hz := (L.pow.deriv _ (p + 1) p1.1).comp x hy
  have p2 : P.pow (a + b * P.pow x N) (p + 1 - 1) = P.pow (a + b * P.pow x N) p := by rw [add_sub_cancel_right]
  have p3 := L.shift (v := x) (e := (N : 𝕜) - 1) (r := P.pow x N * x⁻¹) 1 (-1) H1
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have p4 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜)) (r := x ^ (N : ℤ)) N H1n (by push_cast; ring) rfl
  rw [← p4.2] at k3
  have hA := ((((hasDerivAt_id' x).const_mul (-1)).mul (R.hasDerivAt x)).mul hz).mul_const (a * N * (p + 1) * b ^ (K + 1))⁻¹
  simp only [hkb, p1.1, H1, H2, hB, c1, c2, c3, hNz, mul_eq_zero, or_self, not_false_eq_true, true_and, and_true]
  refine ⟨_, hA, hasDerivAt_const _ _, ?_⟩
  simp only [Pi.mul_apply, Function.comp_apply, p1.2, p2, p3.2]
  generalize P.pow x N = X at *
  generalize b ^ (K + 1) = B at *
  generalize I.ext.fn "Pq" [x] = Y at *
  obtain rfl : Y = (Polynomial.eval x Q * (a + b * X) + Polynomial.eval x R) * B⁻¹ := by
    rw [← k3]
    field_simp
  field_simp
  ring

theorem rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.derivative],
    fun E hE => rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.derivative],
    fun E hE => rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_01_03_07Rule010PolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.conditions rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.body rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.result rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, c4, ⟨-, e0⟩, c5⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  have hcd := fun i : ℕ => (coefficient_head_eq_polynomial_coeff hC hf i rfl)
  have hcd1 := fun i : ℕ => (hcd i).1
  dsimp only [Heads.polynomialCoefficient] at hcd1
  simp only [hdf] at hcd1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  have hT := polynomialOfFunction_eval hf
  have hS1 := finiteSum_weighted_terms_below_leading hC hX hS (F := ⟨fun i => eval I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.pow (.var "x") (.var "i"))), fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.pow (.var "x") (.var "i")))⟩) hf (env "n" * (env "p" + 1)) x
      (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * 1) (by ring) (fun i => by
    simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_natCast, hdf, hcd1 i, zpow_natCast, Heads.polynomialCoefficient, Option.some.injEq, exists_eq_left', not_lt.2 (Int.natCast_nonneg i), false_imp_iff, exists_const, and_self])
  generalize Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩) = T at *
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum] at hcd hN hS1 hT
  have he : ∃ v : 𝕜, I.ext.bindDefined ⟨"rubi1", "Coeff"⟩ [⟨fun v => I.ext.fn "Pq" [v], fun _ => True⟩] [v] ∧
      ∃ n, I.toInt? v = some n ∧ (n < 0 → ¬x = 0) :=
    ⟨((0 : ℕ) : 𝕜), hcd1 0, 0, toInt_natCast I 0, fun h => absurd h (lt_irrefl _)⟩
  simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hS1
  simp only [rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hF ⊢
  simp only [hdf, exists_const, true_and, and_true] at e0 hcd hS1 hF ⊢
  obtain ⟨N, hNd⟩ : ∃ N, N = T.natDegree := ⟨_, rfl⟩
  rw [← hNd] at hN hS1
  simp only [hS1, e0, he, true_and, and_true]
  rw [hN] at c5
  simp only [hN, (hcd N).1, (hcd N).2, true_and, and_true]
  generalize T.coeff N = K at *
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain rfl : n = (N : 𝕜) + 1 := by linear_combination -c5
  obtain ⟨H1, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have q0 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜)) (r := x ^ (N : ℤ)) N H1n (by push_cast; ring) rfl
  have q1 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) - 1) (r := x ^ (N : ℤ) * x⁻¹) (N - 1) H1n (by push_cast; ring) (zpow_sub_one₀ H1n _)
  have q2 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + 1) (r := x ^ (N : ℤ) * x) (N + 1) H1n (by push_cast; ring) (zpow_add_one₀ H1n _)
  have q3 : P.pow x ((N : 𝕜) + 1 - 1) = x ^ (N : ℤ) := by rw [add_sub_cancel_right, q0.2]
  have hy := ((L.pow.deriv x _ H1).const_mul b).const_add a
  have p1 := L.shift (v := a + b * P.pow x ((N : 𝕜) + 1)) (e := p + 1) (r := P.pow (a + b * P.pow x ((N : 𝕜) + 1)) p * (a + b * P.pow x ((N : 𝕜) + 1))) 1 1 H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hz := (L.pow.deriv _ (p + 1) p1.1).comp x hy
  have p2 : P.pow (a + b * P.pow x ((N : 𝕜) + 1)) (p + 1 - 1) = P.pow (a + b * P.pow x ((N : 𝕜) + 1)) p := by rw [add_sub_cancel_right]
  have hA := ((((((hasDerivAt_id' x).const_mul (-1 * b)).mul ((T.hasDerivAt x).add ((L.pow.deriv x _ q0.1).const_mul (-1 * K)))).const_add
    (a * K)).mul hz).mul_const (a * b * ((N : 𝕜) + 1) * (p + 1))⁻¹)
  simp only [← hT, H1, H2, p1.1, q0.1, c1, c2, c3, c4, mul_eq_zero, or_self, not_false_eq_true, true_and, and_true]
  refine ⟨_, hA, hasDerivAt_const _ _, ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, p1.2, p2, q3, q0.2, q1.2, zpow_natCast]
  rw [q2.2] at H2n ⊢
  simp only [zpow_natCast] at H2n ⊢
  field_simp
  ring

theorem rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum],
    fun E hE => rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum],
    fun E hE => rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_01_03_07Rule006PolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
