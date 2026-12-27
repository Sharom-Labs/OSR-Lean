module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules017To021
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionGivenDerivative
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.4: reductions with the derivative of a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hK : I.ext.GivesMeaning Heads.constant.sym Heads.constantMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.conditions rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.body rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.result rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.integrals := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩, c1, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hk := (hK _ _).1 h3
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPolynomialFunction.everywhere hq) x
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have p1 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1) (r := P.pow (I.ext.fn "Qn" [x]) p * I.ext.fn "Qn" [x]) 1 1 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have p2 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1 + -1) (r := P.pow (I.ext.fn "Qn" [x]) p) 1 0 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_zero, mul_one])
  have Hn := L.pow.ne_zero _ _ H
  simp only [hN, hKN] at c2 c3
  have hc0 := (hasDerivAt_const x _).congr_of_eventuallyEq (.of_forall fun v => (hk v x).2)
  dsimp only at hc0
  have hA := ((((L.pow.deriv (I.ext.fn "Qn" [x]) (p + 1) p1.1).comp x hD2).const_mul KM).mul_const (N * (p + 1) * KN)⁻¹)
  simp only [hN, hKN, hM, hKM, toInt_neg_one, zpow_neg_one] at hc0 ⊢
  refine ⟨_, hA, hc0, ?_⟩
  have e : p + 1 - 1 = p := by ring
  simp only [hD1, e]
  simp only [p1, p2, hdp, hdq, hD2, Filter.eventually_true, hN, hKN, hM, hKM, hD1, c1, c2, c3, H, Hn, not_or, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, one_ne_zero, or_false, false_or, mul_eq_zero, exists_const]
  field_simp
  ring

theorem rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.constant, Heads.derivative],
    fun E hE => rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.constant (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.constant, Heads.derivative],
    fun E hE => rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.constant (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.conditions rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.body rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.result rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, c1, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPolynomialFunction.everywhere hq) x
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have p1 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1) (r := P.pow (I.ext.fn "Qn" [x]) p * I.ext.fn "Qn" [x]) 1 1 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have p2 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1 + -1) (r := P.pow (I.ext.fn "Qn" [x]) p) 1 0 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_zero, mul_one])
  have Hn := L.pow.ne_zero _ _ H
  simp only [hN, hKN] at c2 c3
  simp only [hN, hKN, hM, hKM, hD1]
  simp only [p1, p2, hdp, hdq, hD2, Filter.eventually_true, hN, hKN, hM, hKM, hD1, c1, c2, c3, H, Hn, not_or, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, one_ne_zero, or_false, false_or, mul_eq_zero, exists_const]
  field_simp
  ring

theorem rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative],
    fun E hE => rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative],
    fun E hE => rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.conditions (undefinedAtZerosOf rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.body rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.excluded) rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.result rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨⟨⟨_, eM⟩, ⟨_, eN⟩⟩, c1⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, _⟩, _⟩⟩ := hc
  obtain ⟨⟨-, -, H⟩, hx0⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPolynomialFunction.everywhere hq) x
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have p1 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1) (r := P.pow (I.ext.fn "Qn" [x]) p * I.ext.fn "Qn" [x]) 1 1 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have p2 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1 + -1) (r := P.pow (I.ext.fn "Qn" [x]) p) 1 0 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_zero, mul_one])
  have Hn := L.pow.ne_zero _ _ H
  simp only [hN, hKN, hM] at c1 c3
  have c2 : True := trivial
  have q1 := L.pow_eq_of_zpow_eq (v := x) (e := (M : 𝕜) + -1 * N) (r := x ^ ((M : ℤ) - N)) ((M : ℤ) - N) hx0 (by push_cast; ring) rfl
  have q2 := L.pow_eq_of_zpow_eq (v := x) (e := (M : 𝕜) + -1 * N + 1) (r := x ^ ((M : ℤ) - N) * x) ((M : ℤ) - N + 1) hx0
    (by push_cast; ring) (zpow_add_one₀ hx0 _)
  have q3 := L.pow_eq_of_zpow_eq (v := x) (e := (M : 𝕜) + -1 * N + 1 + -1) (r := x ^ ((M : ℤ) - N)) ((M : ℤ) - N) hx0
    (by push_cast; ring) rfl
  simp only [hN, hKN, hM, hKM, hD1]
  simp only [p1, p2, q1, q2, q3, hx0, hdp, hdq, hD2, Filter.eventually_true, hN, hKN, hM, hKM, hD1, c1, c2, c3, H, Hn, not_or, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, one_ne_zero, or_false, false_or, mul_eq_zero, exists_const]
  field_simp
  ring

theorem rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)⟩⟩

theorem rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl)⟩⟩

end OSR.Rubi
