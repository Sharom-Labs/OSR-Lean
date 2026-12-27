module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules009To026
public import OSR.Toolkit.LinearCombinationPolynomials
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

/-! # Rubi section 1.2.3.6: reductions with the coefficients of a remainder -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning)
    (hK : I.ext.GivesMeaning Heads.constant.sym Heads.constantMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.conditions rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.body rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.result rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, ⟨z, hz⟩, cn, ⟨s2, h2⟩, hdS, ⟨ckd, K, hk⟩, hn2, c1, c2, c4, c3, c5, ⟨M, hM⟩⟩ := hc
  have hz0 : 0 < z := LP.lt_intCast 0 z (by simpa only [hz, Int.cast_zero] using cn)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, z = N := ⟨z.toNat, (Int.toNat_of_nonneg hz0.le).symm⟩
  have hN0 : N ≠ 0 := by omega
  have hN : env "n" = (N : 𝕜) := by rw [hz, Int.cast_natCast]
  have hf := (hP _ _).1 h2
  have hdf : ∀ v, I.ext.fnDefined "S" [v] := fun v => (hf.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (((hP _ _).1 h1).choose_spec v).1
  have hT := polynomialOfFunction_eval hf
  have hdeg := natDegree_lt_of_constant LP hX hK (f := ⟨fun v => I.ext.fn "S" [v], fun v => I.ext.fnDefined "S" [v]⟩) (n := N + N) (by omega) (by
    have e : 2 * env "n" = ((N + N : ℕ) : 𝕜) := by rw [hN]; push_cast; ring
    rw [e] at hdS
    exact hdS.imp (fun h => h.2) fun h => h.2)
  have hF0 := hF
  simp only [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hF0
  have hxn : x ≠ 0 := L.pow.ne_zero _ _ hF0.1.1
  have hcc := fun i : ℕ => coefficient_head_eq_polynomial_coeff hC hf i rfl
  have hcc2 := fun i : ℕ => coefficient_head_eq_polynomial_coeff hC hf (N + i) (Nat.cast_add N i).symm
  dsimp only [Heads.polynomialCoefficient] at hcc hcc2
  simp only [hdf] at hcc hcc2
  have hcd := fun i => (hcc i).1
  have hcd2 := fun i => (hcc2 i).1
  have hNi : ∀ i : ℕ, I.toInt? ((N : 𝕜) + i) = some ((N + i : ℕ) : ℤ) := fun i => by rw [← Nat.cast_add, toInt_natCast]
  have hMi : ∀ i : ℕ, I.toInt? ((i : 𝕜) + -1 * M) = some ((i : ℤ) - M) := fun i => by
    rw [← I.toInt?_cast]; congr 1; push_cast; ring
  have hMj : ∀ i : ℕ, I.toInt? ((N : 𝕜) + i + -1 * M) = some (((N + i : ℕ) : ℤ) - M) := fun i => by
    rw [← I.toInt?_cast]; congr 1; push_cast; ring
  have hneg : ∀ i : ℕ, ((i : ℤ) < 0) = False := fun i => eq_false (not_lt.2 (Int.natCast_nonneg i))
  have hneg2 := fun i : ℕ => hneg (N + i)
  have k1 : ∀ (w : 𝕜) (i : ℕ), (fun i => Defined I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) i ∧ (fun i => eval I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) i =
      trinomialTerm (Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "S" [v], fun v => I.ext.fnDefined "S" [v]⟩)) N (env "a") (env "b") (env "c") w i := fun w i => by
    simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hN, hM, toInt_natCast, toInt_ofNat, toInt_neg_one, zpow_neg_one, Int.reduceLT, Int.reduceNeg, Int.reduceNegSucc, forall_const, forall_true_left, c1, hNi, hMi, hMj, hxn, hdf, hcd, hcd2, zpow_natCast, Option.some.injEq, exists_eq_left', exists_eq', hneg, hneg2, not_false_eq_true, false_imp_iff, implies_true, exists_const, and_self, trinomialTerm]
    simp only [(hcc i).2, (hcc2 i).2, true_and]
  have k2 : ∀ i : ℕ, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.app2 .add (.var "i") (.app2 .mul (.int (-1)) (.var "m"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "n") (.var "i")) (.app2 .mul (.int (-1)) (.var "m"))))))) i ∧ (fun i => eval I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.app2 .add (.var "i") (.app2 .mul (.int (-1)) (.var "m"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "n") (.var "i")) (.app2 .mul (.int (-1)) (.var "m"))))))) i =
      (env "a")⁻¹ * (x ^ M)⁻¹ * trinomialResidualTerm (Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "S" [v], fun v => I.ext.fnDefined "S" [v]⟩)) N (env "a") (env "b") (env "c") (env "p") x i := fun i => by
    simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hN, hM, toInt_natCast, toInt_ofNat, toInt_neg_one, zpow_neg_one, Int.reduceLT, Int.reduceNeg, Int.reduceNegSucc, forall_const, forall_true_left, c1, hNi, hMi, hMj, hxn, hdf, hcd, hcd2, zpow_natCast, Option.some.injEq, exists_eq_left', exists_eq', hneg, hneg2, not_false_eq_true, false_imp_iff, implies_true, exists_const, and_self, trinomialResidualTerm]
    simp only [(hcc i).2, (hcc2 i).2, true_and, zpow_sub₀ hxn, zpow_natCast]
    have hWn := zpow_ne_zero M hxn
    field_simp
    try ring
  have hS1 := fun w => finiteSum_head_eq_sum_range hS (f := ⟨fun i => eval I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i"))))),
      fun i => Defined I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))⟩) (b := (N : 𝕜) + -1 * 1) N (by ring) _ fun i _ => k1 w i
  have hS2 := finiteSum_head_eq_sum_range hS (f := ⟨fun i => eval I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.app2 .add (.var "i") (.app2 .mul (.int (-1)) (.var "m"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "n") (.var "i")) (.app2 .mul (.int (-1)) (.var "m")))))),
      fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.app2 .add (.var "i") (.app2 .mul (.int (-1)) (.var "m"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "n") (.var "i")) (.app2 .mul (.int (-1)) (.var "m"))))))⟩) (b := (N : 𝕜) + -1 * 1) N (by ring) _ fun i _ => k2 i
  have he1 : ∃ v, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) v := ⟨((0 : ℕ) : 𝕜), (k1 x 0).1⟩
  have he2 : ∃ v, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.app2 .add (.var "i") (.app2 .mul (.int (-1)) (.var "m"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "n") (.var "i")) (.app2 .mul (.int (-1)) (.var "m"))))))) v := ⟨((0 : ℕ) : 𝕜), (k2 0).1⟩
  obtain ⟨W, hW1, hW2⟩ := exists_polynomial_trinomialTerm_sum_identity (Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "S" [v], fun v => I.ext.fnDefined "S" [v]⟩)) hN0 hdeg (env "a") (env "b") (env "c") (env "p")
  simp only [hW1] at hS1
  rw [← Finset.mul_sum] at hS2
  replace hW2 := hW2 x
  rw [hT] at hW2
  generalize ∑ i ∈ Finset.range N, trinomialResidualTerm (Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "S" [v], fun v => I.ext.fnDefined "S" [v]⟩)) N (env "a") (env "b") (env "c") (env "p") x i = S2 at *
  clear k1 k2 hcc hcc2 hcd hcd2 hNi hMi hMj hF0
  simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, Heads.finiteSum, hN, hM, hdf, toInt_ofNat, toInt_neg_one, zpow_neg_one, c1, Option.some.injEq, exists_eq_left', Int.reduceLT, Int.reduceNeg, Int.reduceNegSucc, not_false_eq_true, false_imp_iff, implies_true, forall_const, forall_true_left, exists_const, true_and, and_true] at hS1 hS2 he1 he2
  have hbc : env "b" * env "c" ≠ 0 := mul_ne_zero c2 c4
  have hB : (env "b" * env "c") ^ (K + 1) ≠ 0 := zpow_ne_zero _ hbc
  have hkb := L.pow_eq_of_zpow_eq (v := env "b" * env "c") (e := I.ext.fn "k" [(N : 𝕜)] + 1) (r := (env "b" * env "c") ^ (K + 1)) (K + 1) hbc
    (by rw [← hN, hk]; push_cast; ring) rfl
  rw [hN] at ckd
  simp only [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hF ⊢
  simp only [hdf, hdq, hN, hM, hn2, ckd, hkb, toInt_ofNat, toInt_neg_one, zpow_ofNat, zpow_neg_one, c1, Option.some.injEq, exists_eq_left', Int.reduceLT, Int.reduceNeg, Int.reduceNegSucc, not_false_eq_true, false_imp_iff, implies_true, forall_const, forall_true_left, exists_const, true_and, and_true] at hF ⊢
  simp only [hS1, hS2, he1, he2, true_and, and_true]
  clear hS1 hS2 he1 he2 hT hdeg hdS h1 h2 hf hn2
  dsimp only at hW2
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨Hm, ⟨H1, H3⟩, H2⟩ := hF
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
  have pw := L.pow_eq_of_zpow_eq (v := x) (e := (M : 𝕜)) (r := x ^ M) M H1n rfl rfl
  have pm := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (M : 𝕜)) (r := (x ^ M)⁻¹) (-M) H1n (by push_cast; ring) (zpow_neg x M)
  have hWn := zpow_ne_zero M H1n
  have hy := (((L.pow.deriv x _ H1).const_mul b).const_add a).add ((L.pow.deriv x _ H3).const_mul c)
  have p1 := L.shift (v := a + b * P.pow x N + c * P.pow x (2 * N)) (e := p + 1)
    (r := P.pow (a + b * P.pow x N + c * P.pow x (2 * N)) p * (a + b * P.pow x N + c * P.pow x (2 * N))) 1 1 H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hz1 := (L.pow.deriv _ (p + 1) p1.1).comp x hy
  have p2 : P.pow (a + b * P.pow x N + c * P.pow x (2 * N)) (p + 1 - 1) =
      P.pow (a + b * P.pow x N + c * P.pow x (2 * N)) p := by rw [add_sub_cancel_right]
  have hA := ((((hasDerivAt_id' x).const_mul (-1)).mul hz1).mul_const
    (a ^ 2 * N * (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (b * c) ^ (K + 1))⁻¹).mul (W.hasDerivAt x)
  simp only [Hm, H1, H3, H2, H2n, pm.1, p1.1, hB, c1, c3, c5, hNz, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, mul_eq_zero, or_self, not_false_eq_true, true_and, and_true]
  refine ⟨_, hA, hasDerivAt_const _ _, ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, p1.2, p2]
  simp only [q0.2, q1.2, q2.2, q3.2, pw.2, pm.2] at H2n ⊢
  generalize P.pow (a + b * x ^ N + c * (x ^ N) ^ 2) p = Z at *
  generalize x ^ M = V at *
  generalize (b * c) ^ (K + 1) = B at *
  generalize b ^ 2 + -1 * 4 * a * c = D at *
  generalize a + b * x ^ N + c * (x ^ N) ^ 2 = Y at *
  field_simp
  linear_combination (-Z) * hW2

theorem rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum, Heads.constant],
    fun E hE => rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.constant (by simp [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum, Heads.constant],
    fun E hE => rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.constant (by simp [rubi01_02_03_06Rule009XPowerTimesPolynomialTimesTrinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
