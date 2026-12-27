module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules035To046AndUnreleasedRules112To115
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationHalves

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion.conditions rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion.body rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion.result rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc2 : I.ext.fn "s" [env "a", env "b"] ≠ 0 := by tauto
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h3 := L.rootDefined_ofNat 3
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · field_simp
    ring

theorem rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion.heads rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion.heads rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion.conditions rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion.body rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion.result rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 2 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 2 := by tauto
  have hc2 : I.ext.fn "s" [env "a", env "b"] ≠ 0 := by tauto
  have hd : env "a" + env "b" * (x ^ 2) ^ 2 ≠ 0 := by
    rw [← pow_mul]; tauto
  obtain ⟨n0, n1, n2, n3⟩ := inv_quadratic_binomial_eq_factored_of_ne_zero_right (u := x ^ 2) hc1 hc2 hd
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

theorem rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion.heads rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion.heads rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule042XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule042XPowerOverBinomialExpansion.conditions rubi01_01_03_02Rule042XPowerOverBinomialExpansion.body rubi01_01_03_02Rule042XPowerOverBinomialExpansion.result rubi01_01_03_02Rule042XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule042XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 2 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 2 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
  have hm : P.powDefined x (env "m") := by tauto
  have hp : P.powDefined x (env "n") := by tauto
  obtain ⟨p1, p2⟩ : P.powDefined x (env "n" * 2⁻¹) ∧
      P.pow x (env "n") = P.pow x (env "n" * 2⁻¹) ^ 2 := by
    by_cases h : ∃ k : ℤ, env "m" = k
    · exact L.pow_eq_pow_half_sq hp (inv_mul_cancel_right₀ two_ne_zero _) (by tauto)
    · have h1 := L.pow_of_nonint _ _ (env "n" * 2⁻¹) h hm
      have h3 := (L.alg.mul_int x _ 2 h1).2
      exact ⟨h1, by
        rw [Int.cast_ofNat, inv_mul_cancel_right₀ (two_ne_zero : (2 : 𝕜) ≠ 0)] at h3
        exact_mod_cast h3⟩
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

theorem rubi01_01_03_02Rule042XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule042XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule042XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule042XPowerOverBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule042XPowerOverBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule042XPowerOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule042XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule042XPowerOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule042XPowerOverBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule042XPowerOverBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule043XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule043XPowerOverBinomialExpansion.conditions rubi01_01_03_02Rule043XPowerOverBinomialExpansion.body rubi01_01_03_02Rule043XPowerOverBinomialExpansion.result rubi01_01_03_02Rule043XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule043XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 2 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 2 := by tauto
  have hc2 : I.ext.fn "s" [env "a", env "b"] ≠ 0 := by tauto
  have hm : P.powDefined x (env "m") := by tauto
  have hp : P.powDefined x (env "n") := by tauto
  obtain ⟨p1, p2⟩ : P.powDefined x (env "n" * 2⁻¹) ∧
      P.pow x (env "n") = P.pow x (env "n" * 2⁻¹) ^ 2 := by
    by_cases h : ∃ k : ℤ, env "m" = k
    · exact L.pow_eq_pow_half_sq hp (inv_mul_cancel_right₀ two_ne_zero _) (by tauto)
    · have h1 := L.pow_of_nonint _ _ (env "n" * 2⁻¹) h hm
      have h3 := (L.alg.mul_int x _ 2 h1).2
      exact ⟨h1, by
        rw [Int.cast_ofNat, inv_mul_cancel_right₀ (two_ne_zero : (2 : 𝕜) ≠ 0)] at h3
        exact_mod_cast h3⟩
  have hd : env "a" + env "b" * P.pow x (env "n" * 2⁻¹) ^ 2 ≠ 0 := by rw [← p2]; tauto
  rw [p2] at hF ⊢
  obtain ⟨p3, p4⟩ := L.alg.mul_int x _ (-1) p1
  obtain ⟨p5, p6⟩ := L.alg.add x _ _ hm p3
  have p7 : env "m" + env "n" * 2⁻¹ * ((-1 : ℤ) : 𝕜) = env "m" + -1 * env "n" * 2⁻¹ := by
    push_cast
    ring
  rw [p7] at p5 p6
  rw [p4, zpow_neg_one] at p6
  have p8 := L.alg.ne_zero _ _ p1
  rw [p6]
  obtain ⟨n0, n1, n2, n3⟩ := inv_quadratic_binomial_eq_factored_of_ne_zero_right (u := P.pow x (env "n" * 2⁻¹)) hc1 hc2 hd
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

theorem rubi01_01_03_02Rule043XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule043XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule043XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule043XPowerOverBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule043XPowerOverBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule043XPowerOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule043XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule043XPowerOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule043XPowerOverBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule043XPowerOverBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion.conditions rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion.body rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion.result rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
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

theorem rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion.heads rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion.heads rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion.conditions rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion.body rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion.result rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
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

theorem rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion.heads rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion.heads rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion.heads], fun E _ =>
    rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
