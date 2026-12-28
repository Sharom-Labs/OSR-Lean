module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Sine-square recurrences with only their scalar divisors -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Only the zeros of the scalar denominator obstruct this direction of the recurrence. -/
def rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors : CalculusRule := { rubi04_01_07Rule035PowerOfSinSquaredReduction with
  id := "integration.rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:15"
  conditions := [.ne (.var "f") (.int 0), .ne (.var "p") (.int 0)] }

theorem rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors.conditions rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors.body rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors.result rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors, rubi04_01_07Rule035PowerOfSinSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨H2, hn3⟩ := hc
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hF)
  have hp1 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + -1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p * (b * I.sin (e + f * x) ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + -1 * 1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p * (b * I.sin (e + f * x) ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
      linear_combination (b * I.sin (e + f * x)) * h)
  have hn4 : 2 * f * p ≠ 0 := by
    rw [show 2 * f * p = 2 * f * p by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn3)
  have hn5 : 2 * p ≠ 0 := by
    rw [show 2 * p = 2 * p by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  refine ⟨hp2.1, ⟨⟨⟨⟨(L.fn.cot_of _ hn1), hF⟩, hn4⟩, hn5⟩, fun _ => FunctionHasDerivativeAt.cot L.fn
      (L.fn.cot_of _ hn1) rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (b * I.sin (e + f * x) ^ 2) p * (2 * I.cos
      (e + f * x) * p - I.cos (e + f * x) - I.fn .cot (e + f * x) * I.sin (e + f * x)))) /
      (2 * p * I.sin (e + f * x))) (L.fn.cot_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (b * I.sin (e + f * x) ^ 2) p * (2 * p - 1))) / (2 * p * I.sin
      (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (b * X1 ^ 2) p = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors_holds_real : rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors_holds_complex : rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


theorem rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "b" || s = "f" || s = "p" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have h : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors, rubi04_01_07Rule035PowerOfSinSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, pow_pos h]

theorem rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" || s = "f" || s = "p" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have h : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have he : Complex.sin 1 = (Real.sin 1 : ℂ) := by
    rw [← Complex.ofReal_one, Complex.ofReal_sin]
  have hh : (Complex.sin 1) ^ 2 ∈ Complex.slitPlane := by
    rw [he, ← Complex.ofReal_pow, Complex.ofReal_mem_slitPlane]
    exact pow_pos h 2
  norm_num [rubi04_01_07Rule035PowerOfSinSquaredReductionWithWrittenDivisors, rubi04_01_07Rule035PowerOfSinSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, hh, Complex.slitPlane_ne_zero hh]

/-- Only the zeros of the scalar denominator obstruct this direction of the recurrence. -/
def rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors : CalculusRule := { rubi04_01_07Rule036PowerOfSinSquaredReduction with
  id := "integration.rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:16"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors.conditions rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors.body rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors.result rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors, rubi04_01_07Rule036PowerOfSinSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨H2, hn3⟩ := hc
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hF)
  have hp1 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + 1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p * (b * I.sin (e + f * x) ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + 1 + -1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
      linear_combination (b * I.sin (e + f * x)) * h)
  have hn4 : b * f * (2 * p + 1) ≠ 0 := by
    rw [show b * f * (2 * p + 1) = b * f * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H2)) (hn3)
  have hn5 : b * (2 * p + 1) ≠ 0 := by
    rw [show b * (2 * p + 1) = b * (2 * p + 1) by ring]
    exact mul_ne_zero (H1) (hn3)
  refine ⟨hp1.1, ⟨⟨⟨⟨(L.fn.cot_of _ hn1), hp1.1⟩, hn4⟩, hn5⟩, fun _ => FunctionHasDerivativeAt.cot L.fn
      (L.fn.cot_of _ hn1) rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (b * I.sin (e + f * x) ^ 2) p * I.sin (e + f * x) * (2 * I.cos
      (e + f * x) * p + I.cos (e + f * x) - I.fn .cot (e + f * x) * I.sin (e + f * x))) /
      (2 * p + 1)) (L.fn.cot_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub (P.pow (b * I.sin (e + f * x) ^ 2) p) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn7 : 2 * p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (b * X1 ^ 2) p = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : 2 * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors_holds_real : rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors_holds_complex : rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


theorem rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "b" || s = "f" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have h : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors, rubi04_01_07Rule036PowerOfSinSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, pow_pos h]

theorem rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" || s = "f" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have h : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have he : Complex.sin 1 = (Real.sin 1 : ℂ) := by
    rw [← Complex.ofReal_one, Complex.ofReal_sin]
  have hh : (Complex.sin 1) ^ 2 ∈ Complex.slitPlane := by
    rw [he, ← Complex.ofReal_pow, Complex.ofReal_mem_slitPlane]
    exact pow_pos h 2
  norm_num [rubi04_01_07Rule036PowerOfSinSquaredReductionWithWrittenDivisors, rubi04_01_07Rule036PowerOfSinSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, hh, Complex.slitPlane_ne_zero hh]

end

end OSR.Rubi
