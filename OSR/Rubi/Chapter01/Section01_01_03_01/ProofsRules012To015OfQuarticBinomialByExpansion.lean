module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules008To022AndUnreleasedRules067To070
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationHalves

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion.conditions rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion.body rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion.result rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h3 := L.rootDefined_ofNat 3
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · field_simp
    ring

theorem rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion.heads rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion.heads rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion.conditions rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion.body rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion.result rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 2 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 2 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
  have hd : env "a" + env "b" * (x ^ 2) ^ 2 ≠ 0 := by
    rw [← pow_mul]; tauto
  obtain ⟨n0, n1, n2, n3⟩ := inv_quadratic_binomial_eq_factored_of_ne_zero_left (u := x ^ 2) hc1 hc2 hd
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · rw [← pow_mul] at n3
    rw [show x ^ 4 = x ^ (2 * 2) from rfl, n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize hD : r + -1 * s * x ^ 2 = D at *
    field_simp
    subst hD
    ring

theorem rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion.heads rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion.heads rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule015OneOverBinomialExpansion.conditions rubi01_01_03_01Rule015OneOverBinomialExpansion.body rubi01_01_03_01Rule015OneOverBinomialExpansion.result rubi01_01_03_01Rule015OneOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule015OneOverBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 2 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 2 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
  have hp : P.powDefined x (env "n") := by tauto
  obtain ⟨p1, p2⟩ := L.pow_eq_pow_half_sq (h := env "n" * 2⁻¹) hp (inv_mul_cancel_right₀ two_ne_zero _)
    (by tauto)
  have hd : env "a" + env "b" * P.pow x (env "n" * 2⁻¹) ^ 2 ≠ 0 := by rw [← p2]; tauto
  rw [p2] at hF ⊢
  obtain ⟨n0, n1, n2, n3⟩ := inv_quadratic_binomial_eq_factored_of_ne_zero_left (u := P.pow x (env "n" * 2⁻¹)) hc1 hc2 hd
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize P.pow x (env "n" * 2⁻¹) = u at *
    generalize hD : r + -1 * s * u = D at *
    field_simp
    subst hD
    ring

theorem rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule015OneOverBinomialExpansion.heads rubi01_01_03_01Rule015OneOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule015OneOverBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule015OneOverBinomialExpansion.heads rubi01_01_03_01Rule015OneOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule015OneOverBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
