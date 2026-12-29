module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules001To018OfLinearPowerByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Expand cotangent and tangent powers with only the written scalar divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor : CalculusRule := { rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion with
  id := "integration.rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:15"
  conditions := [.ne (.var "a") (.int 0)] }

private theorem rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor.conditions rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor.body rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor.result
      rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor, rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨hm, hs, hn⟩, hu⟩ := hF
  have s0 := L.pow.ne_zero _ _ hn
  simp only [sub_eq_add_neg n 1, L.powDefined_sub_one_iff, L.pow_sub_one s0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .cot (c + d * x)) n = q at *
  rw [L.fn.cot_eq] at s0 ⊢
  have hnumerator := left_ne_zero_of_mul s0
  have a0 : a ≠ 0 := by tauto
  have hd : a + b * I.sin (c + d * x) ≠ 0 := by tauto
  field_simp
  ring

theorem rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor_holds_real : rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor_holds_complex : rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor_instance_real :
    let r := rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "c" then Real.pi / 4 else if s = "x" then 0
      else if s = "m" ∨ s = "n" then 1 / 2 else if s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hc := Real.sin_pi_div_four.trans Real.cos_pi_div_four.symm
  have ht : Real.cot (Real.pi / 4) = 1 := by rw [Real.cot_eq_cos_div_sin, hc, div_self hcos]
  norm_num [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor, rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    hc, hcos, ht, Real.tan_pi_div_four,
    intValue?_eq_some_iff]

theorem rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor_instance_complex :
    let r := rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun s => if s = "c" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "x" then 0
      else if s = "m" ∨ s = "n" then 1 / 2 else if s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body := by
  have h0 : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hC := Complex.ofReal_ne_zero.mpr h0
  have hT := congrArg Complex.ofReal Real.tan_pi_div_four
  have hS := congrArg Complex.ofReal (Real.sin_pi_div_four.trans Real.cos_pi_div_four.symm)
  push_cast at hC hT hS
  have hcot : Complex.cot (↑Real.pi / 4) = 1 := by
    rw [Complex.cot, hS, div_self hC]
  norm_num [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionWithWrittenDivisor, rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, hS, hcot, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hC, hT, Complex.cpow_neg_one]

def rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor : CalculusRule := { rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion with
  id := "integration.rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:16"
  conditions := [.ne (.var "a") (.int 0)] }

private theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor.conditions rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor.body rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor.result
      rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor, rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨hm, hs, hn⟩, hu⟩ := hF
  have s0 := L.pow.ne_zero _ _ hn
  simp only [sub_eq_add_neg n 1, L.powDefined_sub_one_iff, L.pow_sub_one s0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.tan (c + d * x)) n = q at *
  rw [L.fn.tan_eq] at s0 ⊢
  have hnumerator := left_ne_zero_of_mul s0
  have a0 : a ≠ 0 := by tauto
  have hd : a + b * I.cos (c + d * x) ≠ 0 := by tauto
  field_simp
  ring

theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor_holds_real : rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor_holds_complex : rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor_instance_real :
    let r := rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "c" then Real.pi / 4 else if s = "x" then 0
      else if s = "m" ∨ s = "n" then 1 / 2 else if s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hc := Real.sin_pi_div_four.trans Real.cos_pi_div_four.symm
  have ht : Real.cot (Real.pi / 4) = 1 := by rw [Real.cot_eq_cos_div_sin, hc, div_self hcos]
  norm_num [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor, rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    hc, hcos, ht, Real.tan_pi_div_four,
    intValue?_eq_some_iff]

theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor_instance_complex :
    let r := rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun s => if s = "c" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "x" then 0
      else if s = "m" ∨ s = "n" then 1 / 2 else if s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body := by
  have h0 : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hC := Complex.ofReal_ne_zero.mpr h0
  have hT := congrArg Complex.ofReal Real.tan_pi_div_four
  have hS := congrArg Complex.ofReal (Real.sin_pi_div_four.trans Real.cos_pi_div_four.symm)
  push_cast at hC hT hS
  have hcot : Complex.cot (↑Real.pi / 4) = 1 := by
    rw [Complex.cot, hS, div_self hC]
  norm_num [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionWithWrittenDivisor, rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, hS, hcot, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hC, hT, Complex.cpow_neg_one]

end OSR.Rubi
