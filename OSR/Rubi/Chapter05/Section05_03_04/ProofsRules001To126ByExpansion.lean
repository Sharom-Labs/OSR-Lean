module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules001To012WithPowersOfLinearInArccotOrArctan
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136
public import OSR.Toolkit.LinearCombinationFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Rubi section 5.3.4: integrands that split into two terms

The terms come from partial fractions, or from `arctanh u = ½ ln (1 + u) - ½ ln (1 - u)`.  No derivative of an arctangent is taken, so
nothing is left out over ℂ. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion.conditions rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion.body rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion.result rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) m := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  simp only [L.powDefined_sub_one_iff, L.pow_sub_one h0]
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (f * x) m = W at *
  generalize P.pow (a + b * I.arctan (c * x)) p = V at *
  field_simp
  ring

theorem rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_real : rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion.HoldsForAllExponents .real := rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex : rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy.conditions rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy.body rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy.result rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) m := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  simp only [L.powDefined_sub_one_iff, L.pow_sub_one h0]
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (f * x) m = W at *
  generalize P.pow (a + b * I.arctan (c * x)) p = V at *
  field_simp
  ring

theorem rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy_holds_real : rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy.HoldsForAllExponents .real := rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy_holds_complex : rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion.conditions rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion.body rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion.result rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) m := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  simp only [L.powDefined_sub_one_iff, L.pow_sub_one h0]
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (f * x) m = W at *
  generalize P.pow (a + b * I.arctan ((c * x)⁻¹)) p = V at *
  field_simp
  ring

theorem rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_real : rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion.HoldsForAllExponents .real := rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex : rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion.conditions rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion.body rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion.result rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) m := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  simp only [L.powDefined_add_one_iff, L.pow_add_one h0]
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  refine ⟨by tauto, by simp only [mul_eq_zero]; tauto, ?_⟩
  generalize P.pow (f * x) m = W at *
  generalize P.pow (a + b * I.arctan ((c * x)⁻¹)) p = V at *
  field_simp
  ring

theorem rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_real : rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion.HoldsForAllExponents .real := rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex : rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.conditions rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.body rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.result rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  clear hc
  simp only [rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hu : I.fnDefined .arctanh (I.ext.fn "u" [x]) := by tauto
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ hu
  try rw [neg_one_mul (I.ext.fn "u" [x])]
  try rw [one_mul (I.ext.fn "u" [x])⁻¹]
  try rw [show -1 * 1 * (I.ext.fn "u" [x])⁻¹ = -(I.ext.fn "u" [x])⁻¹ by ring]
  rw [h7]
  exact ⟨by tauto, by ring⟩

theorem rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads], fun E _ => rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads], fun E _ => rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.conditions rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.body rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.result rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  clear hc
  simp only [rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hu : I.fnDefined .arctanh ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ hu
  try rw [neg_one_mul (I.ext.fn "u" [x])]
  try rw [one_mul (I.ext.fn "u" [x])⁻¹]
  try rw [show -1 * 1 * (I.ext.fn "u" [x])⁻¹ = -(I.ext.fn "u" [x])⁻¹ by ring]
  rw [h7]
  exact ⟨by tauto, by ring⟩

theorem rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads], fun E _ => rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads], fun E _ => rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.conditions rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.body rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.result rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  clear hc
  simp only [rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hu : I.fnDefined .arctanh (I.ext.fn "u" [x]) := by tauto
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ hu
  try rw [neg_one_mul (I.ext.fn "u" [x])]
  try rw [one_mul (I.ext.fn "u" [x])⁻¹]
  try rw [show -1 * 1 * (I.ext.fn "u" [x])⁻¹ = -(I.ext.fn "u" [x])⁻¹ by ring]
  rw [h7]
  exact ⟨by tauto, by ring⟩

theorem rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads], fun E _ => rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads], fun E _ => rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.conditions rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.body rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.result rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  clear hc
  simp only [rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hu : I.fnDefined .arctanh ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ hu
  try rw [neg_one_mul (I.ext.fn "u" [x])]
  try rw [one_mul (I.ext.fn "u" [x])⁻¹]
  try rw [show -1 * 1 * (I.ext.fn "u" [x])⁻¹ = -(I.ext.fn "u" [x])⁻¹ by ring]
  rw [h7]
  exact ⟨by tauto, by ring⟩

theorem rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads], fun E _ => rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads], fun E _ => rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

end OSR.Rubi
