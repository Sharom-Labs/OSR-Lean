module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules055To061
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules023To069
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BracketMoves
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated.heads rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated.heads rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule023LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated.heads rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated.heads rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule024LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated.heads rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated.heads rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule033LinearPowerTimesCosPowerTimesPowerOfFunctionOfLinearOverLinearInSinUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated.heads rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated.heads rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule034LinearPowerTimesSinPowerTimesPowerOfFunctionOfLinearOverLinearInCosUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting.heads rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting.heads rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting.heads rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting.heads rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_09Rule094FunctionTimesTwoSinPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule094FunctionTimesTwoSinPowersRewriting.heads rubi04_07_09Rule094FunctionTimesTwoSinPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule094FunctionTimesTwoSinPowersRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_09Rule094FunctionTimesTwoSinPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule094FunctionTimesTwoSinPowersRewriting.heads rubi04_07_09Rule094FunctionTimesTwoSinPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule094FunctionTimesTwoSinPowersRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_09Rule095FunctionTimesTwoCosPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule095FunctionTimesTwoCosPowersRewriting.heads rubi04_07_09Rule095FunctionTimesTwoCosPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule095FunctionTimesTwoCosPowersRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_09Rule095FunctionTimesTwoCosPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule095FunctionTimesTwoCosPowersRewriting.heads rubi04_07_09Rule095FunctionTimesTwoCosPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule095FunctionTimesTwoCosPowersRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").conditions (rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").body (rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").result (rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H5, H6⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((ι) / 2) (H.exp_neg hq1 (v := -1 * ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((-ι) / 2) (H.exp hq1 (v := ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_eq_add_mul_sub (-I.sin (d * (a + b * I.ln (c * P.pow x n)) ^ 2)) hq1 ?_
  ring

theorem rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion.heads rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion.heads]) rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion (by decide) (by decide)
      (rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").conditions (rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").body (rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").result (rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H5, H6⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((1) / 2) (H.exp_neg hq1 (v := -1 * ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((1) / 2) (H.exp hq1 (v := ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  ring

theorem rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion.heads rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion.heads]) rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion (by decide) (by decide)
      (rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").conditions (rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").body (rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").result (rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H7, H8, H9⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (e * x) m * ι) / 2) (H.exp_neg hq1 (v := -1 * ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (e * x) m * ι)) / 2) (H.exp hq1 (v := ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_eq_add_mul_sub (-(P.pow (e * x) m * I.sin (d * (a + b * I.ln (c * P.pow x n)) ^ 2))) hq1 ?_
  ring

theorem rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion.heads rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion.heads]) rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion (by decide) (by decide)
      (rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").conditions (rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").body (rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").result (rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H7, H8, H9⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (e * x) m) / 2) (H.exp_neg hq1 (v := -1 * ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (e * x) m) / 2) (H.exp hq1 (v := ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  ring

theorem rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion.heads rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion.heads]) rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion (by decide) (by decide)
      (rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

end OSR.Rubi
