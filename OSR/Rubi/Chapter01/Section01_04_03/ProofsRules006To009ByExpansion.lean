module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules006To009
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationHalves

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.conditions rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.body rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.result rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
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
  · have hq : I.root (env "d" + env "e" * x + env "f" * x ^ 2) 2 ≠ 0 := by
      simp only [mul_eq_zero, not_or] at hF
      tauto
    simp only [mul_inv] at n3 ⊢
    rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize I.root (env "d" + env "e" * x + env "f" * x ^ 2) 2 = q at *
    generalize hD : r + s * x = D at *
    generalize hE : r ^ 2 + -1 * r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.heads rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.heads], fun E _ =>
    rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.heads rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.heads], fun E _ =>
    rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.conditions rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.body rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.result rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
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
  · have hq : I.root (env "d" + env "f" * x ^ 2) 2 ≠ 0 := by
      simp only [mul_eq_zero, not_or] at hF
      tauto
    simp only [mul_inv] at n3 ⊢
    rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize I.root (env "d" + env "f" * x ^ 2) 2 = q at *
    generalize hD : r + s * x = D at *
    generalize hE : r ^ 2 + -1 * r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.heads rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.heads rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.conditions rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.body rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.result rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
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
  · have hq : I.root (env "d" + env "e" * x + env "f" * x ^ 2) 2 ≠ 0 := by
      simp only [mul_eq_zero, not_or] at hF
      tauto
    simp only [mul_inv] at n3 ⊢
    rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize I.root (env "d" + env "e" * x + env "f" * x ^ 2) 2 = q at *
    generalize hD : r + -1 * s * x = D at *
    generalize hE : r ^ 2 + r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.heads rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.heads], fun E _ =>
    rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.heads rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.heads], fun E _ =>
    rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.conditions rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.body rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.result rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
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
  · have hq : I.root (env "d" + env "f" * x ^ 2) 2 ≠ 0 := by
      simp only [mul_eq_zero, not_or] at hF
      tauto
    simp only [mul_inv] at n3 ⊢
    rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize I.root (env "d" + env "f" * x ^ 2) 2 = q at *
    generalize hD : r + -1 * s * x = D at *
    generalize hE : r ^ 2 + r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.heads rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.heads rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
