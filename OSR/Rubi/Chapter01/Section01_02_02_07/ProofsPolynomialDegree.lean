module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules029To055AndUnreleasedRules041To042AndVersion4_16Rules002To004
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.7: reductions that lower the degree of a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.conditions (undefinedAtZerosOf rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.body rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.excluded) rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.result rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, ⟨R1, V1⟩⟩, hx0⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 5) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 5)⁻¹)) ((N : ℤ) + (-5)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 5 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 6) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 6 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 7)⁻¹)) ((N : ℤ) + (-7)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, z0, V1a, V1b, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Px" [x] = Q at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + -1 * 3 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + b * x ^ 2 + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (b*x^2 + c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.conditions (undefinedAtZerosOf rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.body rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.excluded) rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.result rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, ⟨R1, V1⟩⟩, hx0⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 5) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 5)⁻¹)) ((N : ℤ) + (-5)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 5 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 6) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 6 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 7)⁻¹)) ((N : ℤ) + (-7)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, z0, V1a, V1b, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Px" [x] = Q at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + -1 * 3 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.conditions (undefinedAtZerosOf rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.body rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.excluded) rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.result rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, ⟨R1, V1⟩⟩, hx0⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 5) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 5)⁻¹)) ((N : ℤ) + (-5)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 5 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 6) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 6 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 7)⁻¹)) ((N : ℤ) + (-7)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, z0, V1a, V1b, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Px" [x] = Q at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + -1 * 3 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + b * x ^ 2 + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (b*x^2 + c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.conditions (undefinedAtZerosOf rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.body rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.excluded) rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.result rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, ⟨R1, V1⟩⟩, hx0⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 5) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 5)⁻¹)) ((N : ℤ) + (-5)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 5 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 6) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 6 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 7)⁻¹)) ((N : ℤ) + (-7)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, z0, V1a, V1b, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Px" [x] = Q at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + -1 * 3 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.heads]) _ rfl)⟩⟩

end OSR.Rubi
