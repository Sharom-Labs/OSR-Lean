module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.CubeRootSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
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

theorem rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion .complex :=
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

theorem rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion .complex :=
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

theorem rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)⟩

end OSR.Rubi
