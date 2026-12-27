module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules012To032
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationHalves

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion.body rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion.result rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc3 : I.ext.fn "s" [env "a", env "b"] ≠ 0 := by tauto
  have hc4 : env "a" ≠ 0 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := fun h => by
    rw [h] at hc1
    simp_all
  have hd : env "a" + env "b" * x ^ 3 ≠ 0 := by
    try simp only [mul_eq_zero, not_or] at hF
    tauto
  obtain ⟨n0, n1, n2, n3⟩ := inv_cubic_binomial_eq_factored (u := x) hc1 hc2 hd
  have h2 : (3 : 𝕜) ≠ 0 := three_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · try simp only [mul_eq_zero, not_or] at hF ⊢
    tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize hD : r + s * x = D at *
    generalize hE : r ^ 2 + -1 * r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion.heads rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion.heads rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion.conditions rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion.body rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion.result rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc3 : I.ext.fn "s" [env "a", env "b"] ≠ 0 := by tauto
  have hc4 : env "a" ≠ 0 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := fun h => by
    rw [h] at hc1
    simp_all
  have hd : env "a" + env "b" * x ^ 3 ≠ 0 := by
    try simp only [mul_eq_zero, not_or] at hF
    tauto
  obtain ⟨n0, n1, n2, n3⟩ := inv_cubic_binomial_eq_factored_of_neg (u := x) hc1 hc2 hd
  have h2 : (3 : 𝕜) ≠ 0 := three_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · try simp only [mul_eq_zero, not_or] at hF ⊢
    tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize hD : r + -1 * s * x = D at *
    generalize hE : r ^ 2 + r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion.heads rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion.heads rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion.conditions rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion.body rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion.result rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc2 : I.ext.fn "r" [env "b", env "a"] ≠ 0 := by tauto
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h3 := L.rootDefined_ofNat 3
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · field_simp
    ring

theorem rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion.heads rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion.heads rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion.conditions rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion.body rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion.result rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc2 : I.ext.fn "r" [env "b", env "a"] ≠ 0 := by tauto
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h3 := L.rootDefined_ofNat 3
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · field_simp
    ring

theorem rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion.heads rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion.heads rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
