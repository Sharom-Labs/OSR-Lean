module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules077To096
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction.conditions rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction.body rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction.result rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction, rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond,
    rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, IsDifferentiableTerm,
    variableExpression, Toolkit.sumExpression, integerExpression, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_one, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_mul, one_mul] at hc hF ⊢
  obtain ⟨_, _, hp1, _, hb, hn, _⟩ := hc
  obtain ⟨⟨hm, hN, hp⟩, _⟩ := hF
  let S := I.sin (env "a" + env "b" * P.pow x (env "n"))
  change P.powDefined S (env "p") at hp
  have hneg := (A.mul_int x (env "n") (-1) hN).1
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hneg
  have hmn := (A.add x (env "m") (-env "n") hm hneg).1
  obtain ⟨hmn1, _⟩ := L.pow_shift_int hmn 1 (q := env "m" + -env "n" + 1) (by norm_num)
  obtain ⟨hp', _⟩ := L.pow_shift_int hp 1 (q := env "p" + 1) (by norm_num)
  obtain ⟨hn', _⟩ := L.pow_shift_int hN (-1) (q := env "n" + -1) (by norm_num)
  have hsum : env "m" + -env "n" + 1 + (env "n" + -1) = env "m" := by ring
  have hm' := (A.add x _ _ hmn1 hn').2
  rw [hsum] at hm'
  have hp0 : env "p" + 1 ≠ 0 := fun h => hp1 (eq_neg_of_add_eq_zero_left h)
  have h0 : env "b" * env "n" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hb hn) hp0
  refine ⟨⟨hmn, hN, hp'⟩, ⟨⟨⟨hmn1, hN, hp'⟩, h0⟩, h0⟩, ?_⟩
  rw [show env "m" + -env "n" + 1 + -1 = env "m" + -env "n" by ring,
    show env "p" + 1 + -1 = env "p" by ring, hm']
  field_simp [hp0]
  ring

private theorem rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction.conditions rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction.body rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction.result rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction, rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond,
    rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, IsDifferentiableTerm,
    variableExpression, Toolkit.sumExpression, integerExpression, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_one, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_mul, one_mul] at hc hF ⊢
  obtain ⟨_, _, hp1, _, hb, hn, _⟩ := hc
  obtain ⟨⟨hm, hN, hp⟩, _⟩ := hF
  let S := I.cos (env "a" + env "b" * P.pow x (env "n"))
  change P.powDefined S (env "p") at hp
  have hneg := (A.mul_int x (env "n") (-1) hN).1
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hneg
  have hmn := (A.add x (env "m") (-env "n") hm hneg).1
  obtain ⟨hmn1, _⟩ := L.pow_shift_int hmn 1 (q := env "m" + -env "n" + 1) (by norm_num)
  obtain ⟨hp', _⟩ := L.pow_shift_int hp 1 (q := env "p" + 1) (by norm_num)
  obtain ⟨hn', _⟩ := L.pow_shift_int hN (-1) (q := env "n" + -1) (by norm_num)
  have hsum : env "m" + -env "n" + 1 + (env "n" + -1) = env "m" := by ring
  have hm' := (A.add x _ _ hmn1 hn').2
  rw [hsum] at hm'
  have hp0 : env "p" + 1 ≠ 0 := fun h => hp1 (eq_neg_of_add_eq_zero_left h)
  have h0 : env "b" * env "n" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hb hn) hp0
  refine ⟨⟨hmn, hN, hp'⟩, ⟨⟨⟨hmn1, hN, hp'⟩, h0⟩, h0⟩, ?_⟩
  rw [show env "m" + -env "n" + 1 + -1 = env "m" + -env "n" by ring,
    show env "p" + 1 + -1 = env "p" by ring, hm']
  field_simp [hp0]
  ring

/-- Instance: `b = m = n = p = x = 1` and `a = π/4 − 1`; both trigonometric bases are nonzero. -/
theorem rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction_holds_real : rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction.HoldsForAllExponents .real :=
  rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction_holds_of_laws InterpretationLaws.real PowerAlgebraLaws.real

/-- Instance: `b = m = n = p = x = 1` and `a = π/4 − 1`; both trigonometric bases are nonzero. -/
theorem rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction_holds_complex : rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction_holds_of_laws InterpretationLaws.complex PowerAlgebraLaws.complex

/-- Instance: `b = m = n = p = x = 1` and `a = π/4 − 1`; both trigonometric bases are nonzero. -/
theorem rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction_holds_real : rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction.HoldsForAllExponents .real :=
  rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction_holds_of_laws InterpretationLaws.real PowerAlgebraLaws.real

/-- Instance: `b = m = n = p = x = 1` and `a = π/4 − 1`; both trigonometric bases are nonzero. -/
theorem rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction_holds_complex : rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction_holds_of_laws InterpretationLaws.complex PowerAlgebraLaws.complex

end OSR.Rubi
