module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules001To048AndUnreleasedRules025To040AndVersion4_16Rules007To018
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.7: more reductions with a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.conditions rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.body rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.result rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, ⟨⟨c3a, c3d⟩, c3⟩, c4, c5⟩ := hc
  obtain ⟨hf0, ⟨R1, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P4x" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k2, k4, hk0, hk2, hk4, hv⟩ := exists_coefficients_of_comp_sq LP hC hX hf
    (g := ⟨fun v => I.ext.fn "P4x" [v ^ 2], fun _ => True⟩) (fun v => ⟨trivial, rfl⟩) c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk2 hk4 hv
  simp only [hk0, hk2, hk4, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk2, hk4, L.pow.pow_two, V1a, V1b, R1, R1n, c3d, c3a, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W0 at *
  have Sq := L.root_sq _ c3d
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = q ^ 2 * a := by
    rw [Sq]
    field_simp
  field_simp
  subst eT0
  ring

theorem rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, ⟨⟨c3a, c3d⟩, c3⟩, c4, c5⟩ := hc
  obtain ⟨hf0, ⟨R1, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P4x" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k2, k4, hk0, hk2, hk4, hv⟩ := exists_coefficients_of_comp_sq LP hC hX hf
    (g := ⟨fun v => I.ext.fn "P4x" [v ^ 2], fun _ => True⟩) (fun v => ⟨trivial, rfl⟩) c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk2 hk4 hv
  simp only [hk0, hk2, hk4, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk2, hk4, L.pow.pow_two, V1a, V1b, R1, R1n, c3d, c3a, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize I.root (a + c * x ^ 4) 2 = W0 at *
  have Sq := L.root_sq _ c3d
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = q ^ 2 * a := by
    rw [Sq]
    field_simp
  field_simp
  subst eT0
  ring

theorem rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.conditions rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.body rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.result rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, ⟨⟨c3a, c3d⟩, c3⟩, c4, c5⟩ := hc
  obtain ⟨hf0, ⟨R1, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P4x" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k2, k4, hk0, hk2, hk4, hv⟩ := exists_coefficients_of_comp_sq LP hC hX hf
    (g := ⟨fun v => I.ext.fn "P4x" [v ^ 2], fun _ => True⟩) (fun v => ⟨trivial, rfl⟩) c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk2 hk4 hv
  simp only [hk0, hk2, hk4, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk2, hk4, L.pow.pow_two, V1a, V1b, R1, R1n, c3d, c3a, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W0 at *
  have Sq := L.root_sq _ c3d
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = q ^ 2 * a := by
    rw [Sq]
    field_simp
  field_simp
  subst eT0
  ring

theorem rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, ⟨⟨c3a, c3d⟩, c3⟩, c4, c5⟩ := hc
  obtain ⟨hf0, ⟨R1, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P4x" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k2, k4, hk0, hk2, hk4, hv⟩ := exists_coefficients_of_comp_sq LP hC hX hf
    (g := ⟨fun v => I.ext.fn "P4x" [v ^ 2], fun _ => True⟩) (fun v => ⟨trivial, rfl⟩) c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk2 hk4 hv
  simp only [hk0, hk2, hk4, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk2, hk4, L.pow.pow_two, V1a, V1b, R1, R1n, c3d, c3a, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize I.root (a + c * x ^ 4) 2 = W0 at *
  have Sq := L.root_sq _ c3d
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = q ^ 2 * a := by
    rw [Sq]
    field_simp
  field_simp
  subst eT0
  ring

theorem rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)⟩

end OSR.Rubi
