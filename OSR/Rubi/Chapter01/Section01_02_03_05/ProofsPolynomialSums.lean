module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules009To024AndVersion4_16Rule010
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.PolynomialSums
import OSR.Toolkit.ReductionGivenDerivative
import OSR.Toolkit.TrinomialSums

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.5: results with a sum over coefficients or a remainder -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.conditions rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.body rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.result rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, ⟨z, hz⟩, cn, hn2, c1, c2, c3, ⟨-, e0⟩, c4⟩ := hc
  have hz0 : 0 < z := LP.lt_intCast 0 z (by simpa only [hz, Int.cast_zero] using cn)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, z = N := ⟨z.toNat, (Int.toNat_of_nonneg hz0.le).symm⟩
  have hN0 : N ≠ 0 := by omega
  have hN : env "n" = (N : 𝕜) := by rw [hz, Int.cast_natCast]
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  have hT := polynomialOfFunction_eval hf
  have hdeg : (Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)).natDegree < N + N := by
    have h2 := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
    dsimp only [Heads.polynomialDegree] at h2
    rw [h2, hN] at c4
    have := LP.lt_intCast (Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)).natDegree (2 * N) (by push_cast; exact c4)
    omega
  have hcc := fun i : ℕ => coefficient_head_eq_polynomial_coeff hC hf i rfl
  have hcc2 := fun i : ℕ => coefficient_head_eq_polynomial_coeff hC hf (N + i) (Nat.cast_add N i).symm
  dsimp only [Heads.polynomialCoefficient] at hcc hcc2
  simp only [hdf] at hcc hcc2
  have hcd := fun i => (hcc i).1
  have hcd2 := fun i => (hcc2 i).1
  have hNi : ∀ i : ℕ, I.toInt? ((N : 𝕜) + i) = some ((N + i : ℕ) : ℤ) := fun i => by rw [← Nat.cast_add, toInt_natCast]
  have hneg : ∀ i : ℕ, ((i : ℤ) < 0) = False := fun i => eq_false (not_lt.2 (Int.natCast_nonneg i))
  have hneg2 := fun i : ℕ => hneg (N + i)
  have k1 : ∀ (w : 𝕜) (i : ℕ), (fun i => Defined I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) i ∧ (fun i => eval I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) i =
      trinomialTerm (Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)) N (env "a") (env "b") (env "c") w i := fun w i => by
    simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hN, toInt_natCast, toInt_ofNat, Int.reduceLT, hNi, hdf, hcd, hcd2, zpow_natCast, Option.some.injEq, exists_eq_left', hneg, hneg2, false_imp_iff, exists_const, and_self, trinomialTerm, trinomialResidualTerm]
    simp only [(hcc i).2, (hcc2 i).2, true_and]
  have k2 : ∀ i : ℕ, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) i ∧ (fun i => eval I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) i =
      trinomialResidualTerm (Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)) N (env "a") (env "b") (env "c") (env "p") x i := fun i => by
    simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hN, toInt_natCast, toInt_ofNat, Int.reduceLT, hNi, hdf, hcd, hcd2, zpow_natCast, Option.some.injEq, exists_eq_left', hneg, hneg2, false_imp_iff, exists_const, and_self, trinomialTerm, trinomialResidualTerm]
    simp only [(hcc i).2, (hcc2 i).2, true_and]
  have hS1 := fun w => finiteSum_head_eq_sum_range hS (f := ⟨fun i => eval I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i"))))),
      fun i => Defined I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))⟩) (b := (N : 𝕜) + -1 * 1) N (by ring) _ fun i _ => k1 w i
  have hS2 := finiteSum_head_eq_sum_range hS (f := ⟨fun i => eval I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i"))))),
      fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))⟩) (b := (N : 𝕜) + -1 * 1) N (by ring) _ fun i _ => k2 i
  have he1 : ∃ v, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) v := ⟨((0 : ℕ) : 𝕜), (k1 x 0).1⟩
  have he2 : ∃ v, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))) v := ⟨((0 : ℕ) : 𝕜), (k2 0).1⟩
  clear k1 k2 hcc hcc2 hcd hcd2 hNi
  obtain ⟨W, hW1, hW2⟩ := exists_polynomial_trinomialTerm_sum_identity (Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)) hN0 hdeg (env "a") (env "b") (env "c") (env "p")
  simp only [hW1] at hS1
  replace hW2 := hW2 x
  rw [hT] at hW2
  generalize ∑ i ∈ Finset.range N, trinomialResidualTerm (Heads.polynomialOfFunction (PartialFunction.val ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)) N (env "a") (env "b") (env "c") (env "p") x i = S2 at *
  simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, Heads.finiteSum, hN, hdf, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT, false_imp_iff, exists_const, true_and, and_true] at hS1 hS2 he1 he2
  simp only [rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hF ⊢
  simp only [hdf, hN, hn2, toInt_ofNat, zpow_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT, false_imp_iff, exists_const, true_and, and_true] at hF ⊢
  simp only [hS1, hS2, he1, he2, true_and, and_true]
  clear hS1 hS2 he1 he2
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  dsimp only at hW2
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
    (a * N * (p + 1) * (b ^ 2 + -1 * 4 * a * c))⁻¹).mul (W.hasDerivAt x)
  simp only [H1, H3, H2, p1.1, c1, c2, c3, hNz, mul_eq_zero, or_self, not_false_eq_true, true_and, and_true]
  refine ⟨_, hA, hasDerivAt_const _ _, ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, p1.2, p2]
  simp only [q0.2, q1.2, q2.2, q3.2] at H2n ⊢
  generalize P.pow (a + b * x ^ N + c * (x ^ N) ^ 2) p = Z at *
  have hD : a * N * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero c1 hNz) c2) c3
  generalize a * N * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = D at *
  field_simp
  linear_combination (-Z) * hW2

theorem rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum],
    fun E hE => rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum],
    fun E hE => rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
