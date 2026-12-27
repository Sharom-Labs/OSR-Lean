module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules005To052
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.QuadraticPartialFractions
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.9: partial fractions over the roots of a quadratic, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule005OneOverTrinomialInSinExpansion.conditions rubi04_01_09Rule005OneOverTrinomialInSinExpansion.body rubi04_01_09Rule005OneOverTrinomialInSinExpansion.result rubi04_01_09Rule005OneOverTrinomialInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule005OneOverTrinomialInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  have hy : P.powDefined (I.sin (d + e * x)) n := by tauto
  have h2 := L.pow_two_mul hy
  rw [h2] at hF ⊢
  generalize P.pow (I.sin (d + e * x)) n = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · rw [one_mul]; linear_combination h

theorem rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule005OneOverTrinomialInSinExpansion.heads rubi04_01_09Rule005OneOverTrinomialInSinExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule005OneOverTrinomialInSinExpansion.heads], fun E _ => rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_09Rule005OneOverTrinomialInSinExpansion.heads rubi04_01_09Rule005OneOverTrinomialInSinExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule005OneOverTrinomialInSinExpansion.heads], fun E _ => rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule006OneOverTrinomialInCosExpansion.conditions rubi04_01_09Rule006OneOverTrinomialInCosExpansion.body rubi04_01_09Rule006OneOverTrinomialInCosExpansion.result rubi04_01_09Rule006OneOverTrinomialInCosExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule006OneOverTrinomialInCosExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  have hy : P.powDefined (I.cos (d + e * x)) n := by tauto
  have h2 := L.pow_two_mul hy
  rw [h2] at hF ⊢
  generalize P.pow (I.cos (d + e * x)) n = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · rw [one_mul]; linear_combination h

theorem rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule006OneOverTrinomialInCosExpansion.heads rubi04_01_09Rule006OneOverTrinomialInCosExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule006OneOverTrinomialInCosExpansion.heads], fun E _ => rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_09Rule006OneOverTrinomialInCosExpansion.heads rubi04_01_09Rule006OneOverTrinomialInCosExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule006OneOverTrinomialInCosExpansion.heads], fun E _ => rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.conditions rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.body rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.result rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  obtain ⟨⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  generalize I.sin (d + e * x) = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions_linear A B hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · linear_combination h

theorem rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.heads rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.heads], fun E _ => rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.heads rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.heads], fun E _ => rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.conditions rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.body rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.result rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  obtain ⟨⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  generalize I.cos (d + e * x) = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions_linear A B hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · linear_combination h

theorem rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.heads rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.heads], fun E _ => rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.heads rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.heads], fun E _ => rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
