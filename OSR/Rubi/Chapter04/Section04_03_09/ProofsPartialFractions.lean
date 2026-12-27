module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules005To034
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.QuadraticPartialFractions
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.3.9: partial fractions over the roots of a quadratic, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule005OneOverTrinomialInTanExpansion.conditions rubi04_03_09Rule005OneOverTrinomialInTanExpansion.body rubi04_03_09Rule005OneOverTrinomialInTanExpansion.result rubi04_03_09Rule005OneOverTrinomialInTanExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_09Rule005OneOverTrinomialInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  have hy : P.powDefined (I.tan (d + e * x)) n := by tauto
  have h2 := L.pow_two_mul hy
  rw [h2] at hF ⊢
  generalize P.pow (I.tan (d + e * x)) n = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · rw [one_mul]; linear_combination h

theorem rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule005OneOverTrinomialInTanExpansion.heads rubi04_03_09Rule005OneOverTrinomialInTanExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule005OneOverTrinomialInTanExpansion.heads], fun E _ => rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_03_09Rule005OneOverTrinomialInTanExpansion.heads rubi04_03_09Rule005OneOverTrinomialInTanExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule005OneOverTrinomialInTanExpansion.heads], fun E _ => rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule006OneOverTrinomialInCotExpansion.conditions rubi04_03_09Rule006OneOverTrinomialInCotExpansion.body rubi04_03_09Rule006OneOverTrinomialInCotExpansion.result rubi04_03_09Rule006OneOverTrinomialInCotExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_09Rule006OneOverTrinomialInCotExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  have hy : P.powDefined (I.fn .cot (d + e * x)) n := by tauto
  have h2 := L.pow_two_mul hy
  rw [h2] at hF ⊢
  generalize P.pow (I.fn .cot (d + e * x)) n = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · rw [one_mul]; linear_combination h

theorem rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule006OneOverTrinomialInCotExpansion.heads rubi04_03_09Rule006OneOverTrinomialInCotExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule006OneOverTrinomialInCotExpansion.heads], fun E _ => rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_03_09Rule006OneOverTrinomialInCotExpansion.heads rubi04_03_09Rule006OneOverTrinomialInCotExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule006OneOverTrinomialInCotExpansion.heads], fun E _ => rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.conditions rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.body rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.result rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  obtain ⟨⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  generalize I.tan (d + e * x) = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions_linear A B hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · linear_combination h

theorem rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.heads rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.heads], fun E _ => rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.heads rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.heads], fun E _ => rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.conditions rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.body rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.result rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  obtain ⟨⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  generalize I.fn .cot (d + e * x) = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions_linear A B hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · linear_combination h

theorem rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.heads rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.heads], fun E _ => rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.heads rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.heads], fun E _ => rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
