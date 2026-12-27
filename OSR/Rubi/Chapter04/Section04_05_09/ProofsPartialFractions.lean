module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules005To028
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.QuadraticPartialFractions
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.5.9: partial fractions over the roots of a quadratic, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule005OneOverTrinomialInSecExpansion.conditions rubi04_05_09Rule005OneOverTrinomialInSecExpansion.body rubi04_05_09Rule005OneOverTrinomialInSecExpansion.result rubi04_05_09Rule005OneOverTrinomialInSecExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_09Rule005OneOverTrinomialInSecExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  have hy : P.powDefined (I.fn .sec (d + e * x)) n := by tauto
  have h2 := L.pow_two_mul hy
  rw [h2] at hF ⊢
  generalize P.pow (I.fn .sec (d + e * x)) n = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · rw [one_mul]; linear_combination h

theorem rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule005OneOverTrinomialInSecExpansion.heads rubi04_05_09Rule005OneOverTrinomialInSecExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule005OneOverTrinomialInSecExpansion.heads], fun E _ => rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_05_09Rule005OneOverTrinomialInSecExpansion.heads rubi04_05_09Rule005OneOverTrinomialInSecExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule005OneOverTrinomialInSecExpansion.heads], fun E _ => rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule006OneOverTrinomialInCscExpansion.conditions rubi04_05_09Rule006OneOverTrinomialInCscExpansion.body rubi04_05_09Rule006OneOverTrinomialInCscExpansion.result rubi04_05_09Rule006OneOverTrinomialInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_09Rule006OneOverTrinomialInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  have hy : P.powDefined (I.fn .csc (d + e * x)) n := by tauto
  have h2 := L.pow_two_mul hy
  rw [h2] at hF ⊢
  generalize P.pow (I.fn .csc (d + e * x)) n = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · rw [one_mul]; linear_combination h

theorem rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule006OneOverTrinomialInCscExpansion.heads rubi04_05_09Rule006OneOverTrinomialInCscExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule006OneOverTrinomialInCscExpansion.heads], fun E _ => rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_05_09Rule006OneOverTrinomialInCscExpansion.heads rubi04_05_09Rule006OneOverTrinomialInCscExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule006OneOverTrinomialInCscExpansion.heads], fun E _ => rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.conditions rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.body rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.result rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  obtain ⟨⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  generalize I.fn .sec (d + e * x) = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions_linear A B hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · linear_combination h

theorem rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.heads rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.heads], fun E _ => rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.heads rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.heads], fun E _ => rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.conditions rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.body rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.result rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  obtain ⟨⟨hd, r0⟩, c0⟩ := hc
  have hr := L.root_sq _ hd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = r at *
  generalize I.fn .csc (d + e * x) = y at *
  have hD : a + b * y + c * y ^ 2 ≠ 0 := by tauto
  obtain ⟨d1, d2, h⟩ := quadratic_partial_fractions_linear A B hr r0 c0 hD
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · linear_combination h

theorem rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.heads rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.heads], fun E _ => rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.heads rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.heads], fun E _ => rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
