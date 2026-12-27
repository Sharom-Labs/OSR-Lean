module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules010To017
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BoundedDegree
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.PolynomialSums
import OSR.Toolkit.ReductionGivenDerivative
import OSR.Toolkit.TrinomialSums

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.5: reductions with the coefficients of a remainder -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.conditions rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.body rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.result rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, ⟨z, hz⟩, cn, ⟨ckd, K, hk⟩, hn2, c1, c2, c4, c3, c5⟩ := hc
  have hz0 : 0 < z := LP.lt_intCast 0 z (by simpa only [hz, Int.cast_zero] using cn)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, z = N := ⟨z.toNat, (Int.toNat_of_nonneg hz0.le).symm⟩
  have hN0 : N ≠ 0 := by omega
  have hN : env "n" = (N : 𝕜) := by rw [hz, Int.cast_natCast]
  have hK : I.toInt? (I.ext.fn "k" [(N : 𝕜)] + 1) = some (K + 1) := by
    rw [← hN, hk]
    simpa using I.toInt?_cast (K + 1)
  rw [hN] at ckd
  have hbc : env "b" * env "c" ≠ 0 := mul_ne_zero c2 c4
  have hB : (env "b" * env "c") ^ (K + 1) ≠ 0 := zpow_ne_zero _ hbc
  have hkb := L.pow_eq_of_zpow_eq (v := env "b" * env "c") (e := I.ext.fn "k" [(N : 𝕜)] + 1) (r := (env "b" * env "c") ^ (K + 1)) (K + 1) hbc
    (by rw [← hN, hk]; push_cast; ring) rfl
  have hneg : ∀ i : ℕ, ((i : ℤ) < 0) = False := fun i => eq_false (not_lt.2 (Int.natCast_nonneg i))
  have hneg2 := fun i : ℕ => hneg (N + i)
  have hzN := hneg N
  have hzN2 := hneg (N + N)
  have h2N : I.toInt? (2 * (N : 𝕜)) = some ((N + N : ℕ) : ℤ) := by
    rw [← toInt_natCast I (N + N)]; congr 1; push_cast; ring
  have hNi : ∀ i : ℕ, I.toInt? ((N : 𝕜) + i) = some ((N + i : ℕ) : ℤ) := fun i => by rw [← Nat.cast_add, toInt_natCast]
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, hq⟩ := hf
  have ev : ∀ v, I.ext.fn "Pq" [v] = q.eval v := fun v => (hq v).2
  have key := division_values_lt hQ hR (f := ⟨fun v => eval I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))),
      fun v => Defined I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")])))⟩)
    (g := ⟨fun v => eval I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))),
      fun v => Defined I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))⟩)
    (d := Polynomial.C (env "a") + Polynomial.C (env "b") * Polynomial.X ^ N + Polynomial.C (env "c") * Polynomial.X ^ (N + N))
    ⟨Polynomial.C ((env "b" * env "c") ^ (K + 1)) * q, fun v => by
      simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hbc, hzN, hzN2, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_ofNat, zpow_ofNat, h2N, hK, ckd, hN, hdf, zpow_natCast, toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, ev, zpow_natCast, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, and_self]⟩
    ⟨Polynomial.C (env "a") + Polynomial.C (env "b") * Polynomial.X ^ N + Polynomial.C (env "c") * Polynomial.X ^ (N + N), fun v => by
      simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hbc, hzN, hzN2, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_ofNat, zpow_ofNat, h2N, hK, ckd, hN, hdf, zpow_natCast, hn2, toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, zpow_natCast, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, and_self]⟩
    (fun v => by
      simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hbc, hzN, hzN2, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_ofNat, zpow_ofNat, h2N, hK, ckd, hN, hdf, zpow_natCast, hn2, toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, zpow_natCast, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, and_self])
    (by rw [trinomial_natDegree _ _ c4 hN0]; omega)
  obtain ⟨Q, R, k1, k2, k3, hdeg⟩ := key
  rw [trinomial_natDegree _ _ c4 hN0] at hdeg
  replace k3 := k3 x
  simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, Heads.polynomialQuotient, Heads.polynomialRemainder, hbc, hzN, hzN2, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_ofNat, zpow_ofNat, h2N, hK, ckd, hN, hdf, zpow_natCast, toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true] at k1 k2 k3
  have hf : Heads.IsPolynomialFunction (⟨fun v => R.eval v, fun _ => True⟩ : PartialFunction 𝕜) := ⟨R, fun _ => ⟨trivial, rfl⟩⟩
  have hTR : Heads.polynomialOfFunction (fun v => R.eval v) = R := Heads.polynomialOfFunction_eq fun _ => rfl
  have hcc := fun i : ℕ => coefficient_head_eq_polynomial_coeff hC hf i rfl
  have hcc2 := fun i : ℕ => coefficient_head_eq_polynomial_coeff hC hf (N + i) (Nat.cast_add N i).symm
  dsimp only [Heads.polynomialCoefficient] at hcc hcc2
  simp only [hTR] at hcc hcc2
  have hcd := fun i => (hcc i).1
  have hcd2 := fun i => (hcc2 i).1
  have j1 : ∀ (w : 𝕜) (i : ℕ), (fun i => Defined I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) i ∧ (fun i => eval I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) i =
      trinomialTerm R N (env "a") (env "b") (env "c") w i := fun w i => by
    simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hbc, hzN, hzN2, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_ofNat, zpow_ofNat, h2N, hK, ckd, hN, hdf, zpow_natCast, toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, Heads.polynomialRemainder, Heads.polynomialQuotient, k1, k2, toInt_natCast, hNi, hcd, hcd2, zpow_natCast, hneg, hneg2, and_self, trinomialTerm]
    simp only [(hcc i).2, (hcc2 i).2, true_and]
  have j2 : ∀ i : ℕ, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) i ∧ (fun i => eval I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) i =
      trinomialResidualTerm R N (env "a") (env "b") (env "c") (env "p") x i := fun i => by
    simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hbc, hzN, hzN2, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_ofNat, zpow_ofNat, h2N, hK, ckd, hN, hdf, zpow_natCast, toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, Heads.polynomialRemainder, Heads.polynomialQuotient, k1, k2, toInt_natCast, hNi, hcd, hcd2, zpow_natCast, hneg, hneg2, and_self, trinomialResidualTerm]
    simp only [(hcc i).2, (hcc2 i).2, true_and]
  have hS1 := fun w => finiteSum_head_eq_sum_range hS (f := ⟨fun i => eval I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i"))))),
      fun i => Defined I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))⟩) (b := (N : 𝕜) + -1 * 1) N (by ring) _ fun i _ => j1 w i
  have hS2 := finiteSum_head_eq_sum_range hS (f := ⟨fun i => eval I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i"))))),
      fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))⟩) (b := (N : 𝕜) + -1 * 1) N (by ring) _ fun i _ => j2 i
  have he1 : ∃ v, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) v := ⟨((0 : ℕ) : 𝕜), (j1 x 0).1⟩
  have he2 : ∃ v, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]) (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) v := ⟨((0 : ℕ) : 𝕜), (j2 0).1⟩
  obtain ⟨W, hW1, hW2⟩ := exists_polynomial_trinomialTerm_sum_identity R hN0 hdeg (env "a") (env "b") (env "c") (env "p")
  simp only [hW1] at hS1
  replace hW2 := hW2 x
  generalize ∑ i ∈ Finset.range N, trinomialResidualTerm R N (env "a") (env "b") (env "c") (env "p") x i = S2 at *
  clear j1 j2 hcc hcc2 hcd hcd2 hNi
  simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, Heads.finiteSum, hbc, hzN, hzN2, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_ofNat, zpow_ofNat, h2N, hK, ckd, hN, hdf, zpow_natCast, toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, Heads.polynomialRemainder, k1, k2] at hS1 hS2 he1 he2
  simp only [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hF ⊢
  simp only [hbc, hzN, hzN2, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_ofNat, zpow_ofNat, h2N, hK, ckd, hN, hdf, zpow_natCast, hn2, toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true] at hF ⊢
  simp only [k1, k2, hkb, true_and, and_true, exists_const] at hF ⊢
  simp only [hS1, hS2, he1, he2, true_and, and_true]
  clear hS1 hS2 he1 he2 hdeg h1 hf hq ev
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H3⟩, H2⟩ := hF
  have hNz : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have q0 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜)) (r := x ^ N) N H1n (by push_cast; ring) (zpow_natCast x N)
  have q1 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) - 1) (r := x ^ N * x⁻¹) (N - 1) H1n (by push_cast; ring)
    (by rw [zpow_sub_one₀ H1n, zpow_natCast])
  have q2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜)) (r := (x ^ N) ^ 2) (2 * N) H1n (by push_cast; ring)
    (by rw [zpow_mul', zpow_natCast, zpow_ofNat])
  have q3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) - 1) (r := (x ^ N) ^ 2 * x⁻¹) (2 * N - 1) H1n (by push_cast; ring)
    (by rw [zpow_sub_one₀ H1n, zpow_mul', zpow_natCast, zpow_ofNat])
  have hy := (((L.pow.deriv x _ H1).const_mul b).const_add a).add ((L.pow.deriv x _ H3).const_mul c)
  have p1 := L.shift (v := a + b * P.pow x N + c * P.pow x (2 * N)) (e := p + 1)
    (r := P.pow (a + b * P.pow x N + c * P.pow x (2 * N)) p * (a + b * P.pow x N + c * P.pow x (2 * N))) 1 1 H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hz1 := (L.pow.deriv _ (p + 1) p1.1).comp x hy
  have p2 : P.pow (a + b * P.pow x N + c * P.pow x (2 * N)) (p + 1 - 1) =
      P.pow (a + b * P.pow x N + c * P.pow x (2 * N)) p := by rw [add_sub_cancel_right]
  have hA := ((((hasDerivAt_id' x).const_mul (-1)).mul hz1).mul_const
    (a * N * (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (b * c) ^ (K + 1))⁻¹).mul (W.hasDerivAt x)
  simp only [H1, H3, H2, p1.1, hB, c1, c3, c5, hNz, mul_eq_zero, or_self, not_false_eq_true, true_and, and_true]
  refine ⟨_, hA, hasDerivAt_const _ _, ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, p1.2, p2]
  simp only [q0.2, q1.2, q2.2, q3.2] at H2n ⊢
  generalize P.pow (a + b * x ^ N + c * (x ^ N) ^ 2) p = Z at *
  have e2 : x ^ (N + N) = (x ^ N) ^ 2 := by rw [pow_add]; ring
  rw [e2] at k3
  generalize I.ext.fn "Pq" [x] = F at *
  generalize (b * c) ^ (K + 1) = B at *
  generalize b ^ 2 + -1 * 4 * a * c = D at *
  obtain rfl : F = (Q.eval x * (a + b * x ^ N + c * (x ^ N) ^ 2) + R.eval x) * B⁻¹ := by
    rw [← k3]
    field_simp
  field_simp
  linear_combination (-Z) * hW2

theorem rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient, Heads.finiteSum],
    fun E hE => rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient, Heads.finiteSum],
    fun E hE => rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_02_03_05Rule010PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
