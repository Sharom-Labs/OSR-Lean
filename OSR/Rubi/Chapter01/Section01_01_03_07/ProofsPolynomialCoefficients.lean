module

public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules005To047
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.CubeRootSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialConstantTerm
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.3.7: more reductions with a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.conditions rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.body rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.result rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4, c5⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3 c4 c5
  simp only [hdf, hk0, hk1, hk2, exists_const, true_and, and_true, and_self] at c3 c4 c5
  obtain rfl : k0 = k1 ^ 2 / k2 := by
    field_simp
    linear_combination -c4
  obtain rfl : a = -b * k1 ^ 3 / k2 ^ 3 := by
    field_simp
    linear_combination c5
  have n1 : k1 + -1 * k2 * x ≠ 0 := fun h => V1 (by
    field_simp
    linear_combination (-b * (k1 ^ 2 + k1 * k2 * x + k2 ^ 2 * x ^ 2)) * h)
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, c2, c3, V1, hf0, n1, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  have n2 : k1 ^ 2 + k1 * k2 * x + k2 ^ 2 * x ^ 2 ≠ 0 := fun h => V1 (by
    field_simp
    linear_combination (-b * (k1 + -1 * k2 * x)) * h)
  have e : -b * k1 ^ 3 / k2 ^ 3 + b * x ^ 3 = -b * ((k1 + -1 * k2 * x) * (k1 ^ 2 + k1 * k2 * x + k2 ^ 2 * x ^ 2)) / k2 ^ 3 := by
    field_simp
    ring
  rw [e]
  have n3 : k1 * (k1 + k2 * x) + k2 ^ 2 * x ^ 2 ≠ 0 := fun h => n2 (by linear_combination h)
  field_simp

theorem rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_int_or_iff, or_iff_of_two_thirds_not_int, true_and, and_true, and_self] at c3
  have hu : P.powDefined a (1 * 3⁻¹) := by tauto
  have hw : P.powDefined b (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined a (2 * 3⁻¹) := by tauto
  have hw2 : P.powDefined b (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.pow_one_third_cubed_and_ne_zero hu
  obtain ⟨v3, v0⟩ := LP.pow_one_third_cubed_and_ne_zero hw
  rw [(LP.pow_two_thirds_eq_cube_root_sq hu2).2, (LP.pow_two_thirds_eq_cube_root_sq hw2).2] at c3
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, hw, u0, v0, c2, V1, hf0, one_third_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow a (1 * 3⁻¹) = U at *
  generalize P.pow b (1 * 3⁻¹) = V at *
  clear hu hw hu2 hw2
  obtain ⟨q, rfl⟩ : ∃ q, U = q * V := ⟨U / V, by field_simp⟩
  obtain rfl : a = (q * V) ^ 3 := by linear_combination -u3
  obtain rfl : b = V ^ 3 := by linear_combination -v3
  obtain rfl : k0 = q * k1 + 2 * q ^ 2 * k2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v0)
    linear_combination c3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (V ^ 3 * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (V ^ 3 * (q + x)) * h)
  have e : (q * V) ^ 3 + V ^ 3 * x ^ 3 = V ^ 3 * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [mul_inv_cancel_right₀ v0, e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_int_or_iff, or_iff_of_two_thirds_not_int, true_and, and_true, and_self] at c3
  have hu : P.powDefined (-1 * a) (1 * 3⁻¹) := by tauto
  have hw : P.powDefined (-1 * b) (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined (-1 * a) (2 * 3⁻¹) := by tauto
  have hw2 : P.powDefined (-1 * b) (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.pow_one_third_cubed_and_ne_zero hu
  obtain ⟨v3, v0⟩ := LP.pow_one_third_cubed_and_ne_zero hw
  rw [(LP.pow_two_thirds_eq_cube_root_sq hu2).2, (LP.pow_two_thirds_eq_cube_root_sq hw2).2] at c3
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, hw, u0, v0, c2, V1, hf0, one_third_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a) (1 * 3⁻¹) = U at *
  generalize P.pow (-1 * b) (1 * 3⁻¹) = V at *
  clear hu hw hu2 hw2
  obtain ⟨q, rfl⟩ : ∃ q, U = q * V := ⟨U / V, by field_simp⟩
  obtain rfl : a = -(q * V) ^ 3 := by linear_combination u3
  obtain rfl : b = -V ^ 3 := by linear_combination v3
  obtain rfl : k0 = q * k1 + 2 * q ^ 2 * k2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v0)
    linear_combination c3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (-V ^ 3 * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (-V ^ 3 * (q + x)) * h)
  have e : -(q * V) ^ 3 + -V ^ 3 * x ^ 3 = -V ^ 3 * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [mul_inv_cancel_right₀ v0, e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_int_or_iff, or_iff_of_two_thirds_not_int, true_and, and_true, and_self] at c3
  have hu : P.powDefined (-1 * a) (1 * 3⁻¹) := by tauto
  have hw : P.powDefined b (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined (-1 * a) (2 * 3⁻¹) := by tauto
  have hw2 : P.powDefined b (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.pow_one_third_cubed_and_ne_zero hu
  obtain ⟨v3, v0⟩ := LP.pow_one_third_cubed_and_ne_zero hw
  rw [(LP.pow_two_thirds_eq_cube_root_sq hu2).2, (LP.pow_two_thirds_eq_cube_root_sq hw2).2] at c3
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, hw, u0, v0, c2, V1, hf0, one_third_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a) (1 * 3⁻¹) = U at *
  generalize P.pow b (1 * 3⁻¹) = V at *
  clear hu hw hu2 hw2
  obtain ⟨q, rfl⟩ : ∃ q, U = q * V := ⟨U / V, by field_simp⟩
  obtain rfl : a = -(q * V) ^ 3 := by linear_combination u3
  obtain rfl : b = V ^ 3 := by linear_combination -v3
  obtain rfl : k0 = -q * k1 + 2 * q ^ 2 * k2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v0)
    linear_combination c3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (V ^ 3 * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (V ^ 3 * (x - q)) * h)
  have e : -(q * V) ^ 3 + V ^ 3 * x ^ 3 = V ^ 3 * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [mul_inv_cancel_right₀ v0, e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_int_or_iff, or_iff_of_two_thirds_not_int, true_and, and_true, and_self] at c3
  have hu : P.powDefined a (1 * 3⁻¹) := by tauto
  have hw : P.powDefined (-1 * b) (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined a (2 * 3⁻¹) := by tauto
  have hw2 : P.powDefined (-1 * b) (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.pow_one_third_cubed_and_ne_zero hu
  obtain ⟨v3, v0⟩ := LP.pow_one_third_cubed_and_ne_zero hw
  rw [(LP.pow_two_thirds_eq_cube_root_sq hu2).2, (LP.pow_two_thirds_eq_cube_root_sq hw2).2] at c3
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, hw, u0, v0, c2, V1, hf0, one_third_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow a (1 * 3⁻¹) = U at *
  generalize P.pow (-1 * b) (1 * 3⁻¹) = V at *
  clear hu hw hu2 hw2
  obtain ⟨q, rfl⟩ : ∃ q, U = q * V := ⟨U / V, by field_simp⟩
  obtain rfl : a = (q * V) ^ 3 := by linear_combination -u3
  obtain rfl : b = -V ^ 3 := by linear_combination v3
  obtain rfl : k0 = -q * k1 + 2 * q ^ 2 * k2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v0)
    linear_combination c3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (-V ^ 3 * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (-V ^ 3 * (x - q)) * h)
  have e : (q * V) ^ 3 + -V ^ 3 * x ^ 3 = -V ^ 3 * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [mul_inv_cancel_right₀ v0, e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined (a * b⁻¹) (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined (a * b⁻¹) (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  rw [(LP.pow_two_thirds_eq_cube_root_sq hu2).2] at c3
  obtain ⟨u3, u0⟩ := LP.pow_one_third_cubed_and_ne_zero hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c2, V1, hf0, one_third_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a * b⁻¹) (1 * 3⁻¹) = q at *
  obtain rfl : a = q ^ 3 * b := by
    field_simp at u3
    linear_combination -u3
  obtain rfl : k0 = q * k1 + 2 * q ^ 2 * k2 := by linear_combination c3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (q + x)) * h)
  have e : q ^ 3 * b + b * x ^ 3 = b * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined (a * b⁻¹) 3⁻¹ := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.pow_inv_three_cubed_and_ne_zero hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c2, V1, hf0, inv_three_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a * b⁻¹) 3⁻¹ = q at *
  obtain rfl : a = q ^ 3 * b := by
    field_simp at u3
    linear_combination -u3
  obtain rfl : k0 = q * k1 + 2 * q ^ 2 * k2 := by linear_combination c3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (q + x)) * h)
  have e : q ^ 3 * b + b * x ^ 3 = b * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined (-1 * a * b⁻¹) (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined (-1 * a * b⁻¹) (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  rw [(LP.pow_two_thirds_eq_cube_root_sq hu2).2] at c3
  obtain ⟨u3, u0⟩ := LP.pow_one_third_cubed_and_ne_zero hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c2, V1, hf0, one_third_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a * b⁻¹) (1 * 3⁻¹) = q at *
  obtain rfl : a = -q ^ 3 * b := by
    field_simp at u3
    linear_combination u3
  obtain rfl : k0 = -q * k1 + 2 * q ^ 2 * k2 := by linear_combination c3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (x - q)) * h)
  have e : -q ^ 3 * b + b * x ^ 3 = b * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined (-1 * a * b⁻¹) 3⁻¹ := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.pow_inv_three_cubed_and_ne_zero hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c2, V1, hf0, inv_three_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a * b⁻¹) 3⁻¹ = q at *
  obtain rfl : a = -q ^ 3 * b := by
    field_simp at u3
    linear_combination u3
  obtain rfl : k0 = -q * k1 + 2 * q ^ 2 * k2 := by linear_combination c3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (x - q)) * h)
  have e : -q ^ 3 * b + b * x ^ 3 = b * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, V1, c1, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize eT0 : a + b * x ^ 3 = Y0 at *
  field_simp

theorem rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  obtain ⟨r2, z0⟩ := L.root_of_pos _ c2.2
  have hu : P.powDefined (a * b⁻¹) (1 * 3⁻¹) := L.root_pow _ _ r2 z0
  obtain ⟨u3, u0⟩ := LP.pow_one_third_cubed_and_ne_zero hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c4, c3, V1, hf0, one_third_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a * b⁻¹) (1 * 3⁻¹) = q at *
  obtain rfl : a = q ^ 3 * b := by
    field_simp at u3
    linear_combination -u3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (q + x)) * h)
  have e : q ^ 3 * b + b * x ^ 3 = b * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.body rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.result rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  obtain ⟨r2, z0⟩ := L.root_of_pos _ c2.2
  have hu : P.powDefined (-1 * a * b⁻¹) (1 * 3⁻¹) := L.root_pow _ _ r2 z0
  obtain ⟨u3, u0⟩ := LP.pow_one_third_cubed_and_ne_zero hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c4, c3, V1, hf0, one_third_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a * b⁻¹) (1 * 3⁻¹) = q at *
  obtain rfl : a = -q ^ 3 * b := by
    field_simp at u3
    linear_combination u3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (x - q)) * h)
  have e : -q ^ 3 * b + b * x ^ 3 = b * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.conditions rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.body rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.result rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨s1, h1⟩ := hc
  obtain ⟨hf0, ⟨⟨H1, R1⟩, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + b * P.pow x n ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨K, hK⟩ := exists_coeff hC hf (k := 0) (0) (Nat.cast_zero.symm)
  dsimp only [Heads.polynomialCoefficient] at hK
  have p1 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, mul_ne_zero_iff, mul_eq_zero]
  simp only [hdf, hK, L.pow.pow_two, p1, H1, H1v, H1n, V1a, V1b, R1, R1n, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (x) n = X0 at *
  generalize I.root (a + b * P.pow x n) 2 = W0 at *
  field_simp
  ring

theorem rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.conditions rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.body rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.result rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2⟩ := hc
  obtain ⟨hf0, ⟨H1, H2⟩⟩ := hF
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨j, hj⟩ := natural_succ LP c1 c2
  obtain ⟨K, hK⟩ := exists_coeff hC hf (k := n + -1 * 1) (j) (by linear_combination hj)
  dsimp only [Heads.polynomialCoefficient] at hK
  have p1 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * ((a + b * P.pow x n))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow (x) n * (((x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, mul_ne_zero_iff, mul_eq_zero]
  simp only [hdf, hK, L.pow.pow_two, p1, p2, p3, p4, H2, H1, H1v, H2v, H2n, H1n, c1, c2, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n) p = X0 at *
  generalize P.pow (x) n = X1 at *
  generalize eT0 : a + b * P.pow x n = Y0 at *
  field_simp
  subst eT0
  ring

theorem rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.conditions rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.body rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.result rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  have h2 : P.pow (2 : 𝕜) (-1) = 2⁻¹ := by simpa using L.pow.pow_int 2 (-1)
  simp only [h2, true_or, true_and] at hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨H1, hf0⟩, ⟨H2, H3⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hXn : P.pow x n = P.pow x (n * 2⁻¹) ^ 2 := (L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) (2) (0) H1
      (by ring) (by push_cast; ring) (by simp only [pow_zero, zpow_zero, zpow_ofNat, mul_one])).2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P3" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := polynomial_coefficients_of_degree_le_three LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hk3 hv
  have p1 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow (x) (n * 2⁻¹) * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * ((a + b * P.pow x n))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b * P.pow x n) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv (P.pow x (n * 2⁻¹)), hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, p4, p5, H1, H3, H2, H2v, H1v, H3v, H1n, H3n, H2n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n) p = X0 at *
  generalize P.pow (x) n = X1 at *
  generalize P.pow (x) (n * 2⁻¹) = X2 at *
  generalize eT0 : a + b * P.pow x n = Y0 at *
  subst hXn
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
