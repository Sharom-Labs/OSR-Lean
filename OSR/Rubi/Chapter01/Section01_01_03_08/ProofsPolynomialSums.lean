module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules003To028
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules012To029
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialDivisionValues
import OSR.Toolkit.PolynomialEvenDivision
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.PolynomialSums
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.3.8: results with a sum over coefficients or a remainder -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.conditions rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.body rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.result rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
    (u := env "m" + env "n" * env "p") hg e1
  replace h0 := h0 fun i hi => by
    simpa only [toInt_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, ne_eq] using hi
  have hcd := fun i : ℕ => (coefficient_head_eq_polynomial_coeff hC hf i rfl).1
  dsimp only [Heads.polynomialCoefficient] at hcd
  simp only [hdf] at hcd
  have key := exists_polynomial_of_sum_coefficients_div hC hX hS hf _ h0 (F := fun w => ⟨fun i => eval I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")])) (.pow (.var "x") (.var "i"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "i")) (.int 1)) (.int (-1)))), fun i => Defined I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")])) (.pow (.var "x") (.var "i"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "i")) (.int 1)) (.int (-1))))⟩) (fun w i hi => by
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
  simp only [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "m" = m, env "c" = c at *
  obtain ⟨⟨hcx, -⟩, H1, H2⟩ := hF
  have he : ∃ v : 𝕜, (I.ext.bindDefined ⟨"rubi1", "Coeff"⟩ [⟨fun v => I.ext.fn "Pq" [v], fun _ => True⟩] [v] ∧
      ∃ n, I.toInt? v = some n ∧ (n < 0 → ¬x = 0)) ∧ ¬m + n * p + v + 1 = 0 :=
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
  have hcn := L.pow.ne_zero _ _ hcx
  have hcn1 := left_ne_zero_of_mul hcn
  have hw := (L.pow.deriv _ m hcx).comp x ((hasDerivAt_id' x).const_mul c)
  have p4 := L.shift (v := c * x) (e := m - 1) (r := P.pow (c * x) m * (c * x)⁻¹) 1 (-1) hcx
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  refine ⟨_, (hw.mul hz).mul hs, hasDerivAt_const _ _, ⟨⟨hcx, H1, H2⟩, hcx, H1, p1.1⟩, ?_⟩
  simp only [Pi.mul_apply, Function.comp_apply, ← hS2 x, p1.2, p2.2, p3.2, p4.2]
  field_simp
  ring

theorem rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum],
    fun E hE => rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum],
    fun E hE => rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.conditions rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.body rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.result rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, ⟨z, hz⟩, cn, cm, cm0, ⟨ckd, K, hk⟩, c1, c2, c3⟩ := hc
  obtain ⟨N, hN⟩ : ∃ N : ℕ, z = N := ⟨z.toNat, (Int.toNat_of_nonneg (LP.lt_intCast 0 z (by simpa only [hz, Int.cast_zero] using cn)).le).symm⟩
  have hN0 : N ≠ 0 := by
    have := LP.lt_intCast 0 z (by simpa only [hz, Int.cast_zero] using cn)
    omega
  replace hN : env "n" = (N : 𝕜) := by rw [hz, hN, Int.cast_natCast]
  obtain ⟨M, hM⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP cm cm0
  have hK : I.toInt? (I.ext.fn "k" [(M : 𝕜), (N : 𝕜)] + 1) = some (K + 1) := by
    rw [← hN, ← hM, hk]
    simpa using I.toInt?_cast (K + 1)
  rw [hN, hM] at ckd
  have hB : env "b" ^ (K + 1) ≠ 0 := zpow_ne_zero _ c2
  have hzN : ((N : ℤ) < 0) = False := eq_false (not_lt.2 (Int.natCast_nonneg N))
  have hzM : ((M : ℤ) < 0) = False := eq_false (not_lt.2 (Int.natCast_nonneg M))
  have hkb := L.pow_eq_of_zpow_eq (v := env "b") (e := I.ext.fn "k" [(M : 𝕜), (N : 𝕜)] + 1) (r := env "b" ^ (K + 1)) (K + 1) c2
    (by rw [← hN, ← hM, hk]; push_cast; ring) rfl
  have hNz : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, hq⟩ := hf
  have ev : ∀ v, I.ext.fn "Pq" [v] = q.eval v := fun v => (hq v).2
  have key := division_values hQ hR (f := ⟨fun v => eval I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "m"), (.var "n")])) (.int 1))) (.pow (.var "x") (.var "m"))) (.fn "Pq" (.args [(.var "x")]))),
      fun v => Defined I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "m"), (.var "n")])) (.int 1))) (.pow (.var "x") (.var "m"))) (.fn "Pq" (.args [(.var "x")])))⟩)
    (g := ⟨fun v => eval I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))),
      fun v => Defined I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))⟩)
    ⟨Polynomial.C (env "b" ^ (K + 1)) * Polynomial.X ^ M * q, fun v => by
      simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, hN, hM, hK, ckd, c2, hzN, hzM, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, hdf, ev, zpow_natCast,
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
    List.map_nil, hN, hM, c2, hzN, hzM, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, zpow_natCast, Polynomial.eval_add,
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
    List.map_nil, hN, hM, c2, hzN, hzM, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, zpow_natCast, zero_pow hN0, mul_zero, add_zero]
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
    List.map_nil, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.derivative, hN, hM, hK, ckd, hdf, c2, hzN, hzM, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true] at k1 k2 k3 hR1
  simp only [rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hF ⊢
  simp only [hN, hM, hdf, hK, ckd, c2, hzN, hzM, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one_eq_some, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true] at hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [k1, k2, hR1, true_and, and_true, exists_const]
  obtain ⟨hxm, H1, H2⟩ := hF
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
  have hxM := L.pow_eq_of_zpow_eq (v := x) (e := (M : 𝕜)) (r := x ^ (M : ℤ)) M H1n (by push_cast; ring) rfl
  have hWn := zpow_ne_zero (M : ℤ) H1n
  rw [hxM.2]
  have hA := ((((hasDerivAt_id' x).const_mul (-1)).mul (R.hasDerivAt x)).mul hz).mul_const (a * N * (p + 1) * b ^ (K + 1))⁻¹
  simp only [hkb, p1.1, H1, H2, hxm, hB, c1, c2, c3, hNz, mul_eq_zero, or_self, not_false_eq_true, true_and, and_true]
  refine ⟨_, hA, hasDerivAt_const _ _, ?_⟩
  simp only [Pi.mul_apply, Function.comp_apply, p1.2, p2, p3.2]
  generalize P.pow x N = X at *
  generalize b ^ (K + 1) = B at *
  generalize I.ext.fn "Pq" [x] = Y at *
  generalize x ^ (M : ℤ) = W at *
  obtain rfl : Y = (Polynomial.eval x Q * (a + b * X) + Polynomial.eval x R) * (B * W)⁻¹ := by
    rw [← k3]
    field_simp
  field_simp
  ring

theorem rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.derivative],
    fun E hE => rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.derivative],
    fun E hE => rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_01_03_08Rule012XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
