module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules017To032
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").conditions (rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").body (rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").result (rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan (e + f * x)) n * B * I.tan (e + f * x))) hq1 ?_
  ring

theorem rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion.heads rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion.heads]) rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion (by decide) (by decide)
      (rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").conditions (rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").body (rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").result (rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan (e + f * x)) n * B * I.tan (e + f * x))) hq1 ?_
  ring

theorem rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion.heads rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion.heads]) rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion (by decide) (by decide)
      (rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E))⟩

end

end OSR.Rubi
