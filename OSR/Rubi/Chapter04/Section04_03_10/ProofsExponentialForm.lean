module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules001To024AndUnreleasedRule027
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialForm

@[expose] public section

/-! # Rubi section 4.3.10: reductions through a complex exponential, over ℂ -/

noncomputable section

namespace OSR.Rubi

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_10Rule001LinearPowerTimesTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule001LinearPowerTimesTanReduction.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule001LinearPowerTimesTanReduction.withImaginaryVariable "ι").body (rubi04_03_10Rule001LinearPowerTimesTanReduction.withImaginaryVariable "ι").result
      (rubi04_03_10Rule001LinearPowerTimesTanReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule001LinearPowerTimesTanReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule001LinearPowerTimesTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "k" = k, env "f" = f, env "fz" = fz, env "ι" = ι at *
  obtain ⟨hι, -, -, hm, d0, -, f0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + k * I.pi + f * (0 + fz * ι) * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * (0 + fz * ι) * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * (0 + fz * ι) * x) rfl
  have x0 := E0.exp_mul L (-2) (-(2 * ι * k * I.pi)) (2 * (-(ι * e) + f * fz * x)) (by push_cast; linear_combination (2*f*fz*x) * hι)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  have D2 : 1 + (X0 ^ 2)⁻¹ ≠ 0 := by
    have : 1 + (X0 ^ 2)⁻¹ = (X0 ^ 2 + 1) * (X0 ^ 2)⁻¹ := by field_simp
    rw [this]; exact mul_ne_zero D0 (inv_ne_zero (pow_ne_zero 2 X00))
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, mul_assoc (P.pow (c + d * x) m), x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_03_10Rule001LinearPowerTimesTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule001LinearPowerTimesTanReduction.heads rubi04_03_10Rule001LinearPowerTimesTanReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule001LinearPowerTimesTanReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule001LinearPowerTimesTanReduction.heads]) rubi04_03_10Rule001LinearPowerTimesTanReduction (by decide)
      (by decide) (rubi04_03_10Rule001LinearPowerTimesTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule002LinearPowerTimesTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule002LinearPowerTimesTanReduction.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule002LinearPowerTimesTanReduction.withImaginaryVariable "ι").body (rubi04_03_10Rule002LinearPowerTimesTanReduction.withImaginaryVariable "ι").result
      (rubi04_03_10Rule002LinearPowerTimesTanReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule002LinearPowerTimesTanReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule002LinearPowerTimesTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "k" = k, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, -, -, hm, d0, -, f0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + k * I.pi + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * x) rfl
  have x0 := E0.exp_mul L (2) (2 * ι * k * I.pi) (2 * ι * (e + f * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, mul_assoc (P.pow (c + d * x) m), x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D1⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_03_10Rule002LinearPowerTimesTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule002LinearPowerTimesTanReduction.heads rubi04_03_10Rule002LinearPowerTimesTanReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule002LinearPowerTimesTanReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule002LinearPowerTimesTanReduction.heads]) rubi04_03_10Rule002LinearPowerTimesTanReduction (by decide)
      (by decide) (rubi04_03_10Rule002LinearPowerTimesTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule003LinearPowerTimesTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule003LinearPowerTimesTanReduction.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule003LinearPowerTimesTanReduction.withImaginaryVariable "ι").body (rubi04_03_10Rule003LinearPowerTimesTanReduction.withImaginaryVariable "ι").result
      (rubi04_03_10Rule003LinearPowerTimesTanReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule003LinearPowerTimesTanReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule003LinearPowerTimesTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "fz" = fz, env "ι" = ι at *
  obtain ⟨hι, -, hm, d0, f0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * (0 + fz * ι) * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * (0 + fz * ι) * x) rfl
  have c0 := E0.cos (e + f * (0 + fz * ι) * x) rfl
  have x0 := E0.exp (-2) (2 * (-(ι * e) + f * fz * x)) (by push_cast; linear_combination (2*f*fz*x) * hι)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  have D2 : 1 + (X0 ^ 2)⁻¹ ≠ 0 := by
    have : 1 + (X0 ^ 2)⁻¹ = (X0 ^ 2 + 1) * (X0 ^ 2)⁻¹ := by field_simp
    rw [this]; exact mul_ne_zero D0 (inv_ne_zero (pow_ne_zero 2 X00))
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_03_10Rule003LinearPowerTimesTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule003LinearPowerTimesTanReduction.heads rubi04_03_10Rule003LinearPowerTimesTanReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule003LinearPowerTimesTanReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule003LinearPowerTimesTanReduction.heads]) rubi04_03_10Rule003LinearPowerTimesTanReduction (by decide)
      (by decide) (rubi04_03_10Rule003LinearPowerTimesTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule004LinearPowerTimesTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule004LinearPowerTimesTanReduction.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule004LinearPowerTimesTanReduction.withImaginaryVariable "ι").body (rubi04_03_10Rule004LinearPowerTimesTanReduction.withImaginaryVariable "ι").result
      (rubi04_03_10Rule004LinearPowerTimesTanReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule004LinearPowerTimesTanReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule004LinearPowerTimesTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, -, hm, d0, f0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D1⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_03_10Rule004LinearPowerTimesTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule004LinearPowerTimesTanReduction.heads rubi04_03_10Rule004LinearPowerTimesTanReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule004LinearPowerTimesTanReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule004LinearPowerTimesTanReduction.heads]) rubi04_03_10Rule004LinearPowerTimesTanReduction (by decide)
      (by decide) (rubi04_03_10Rule004LinearPowerTimesTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule017LinearPowerOverLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule017LinearPowerOverLinearInTanReduction.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule017LinearPowerOverLinearInTanReduction.withImaginaryVariable "ι").body (rubi04_03_10Rule017LinearPowerOverLinearInTanReduction.withImaginaryVariable "ι").result
      (rubi04_03_10Rule017LinearPowerOverLinearInTanReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule017LinearPowerOverLinearInTanReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule017LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "k" = k, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, -, hab, -, hm, d0, a0, b0, -, f0⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + k * I.pi + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * x) rfl
  have x0 := E0.exp_mul L (2) (2 * ι * k * I.pi) (2 * ι * (e + f * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have F1 : (a + ι * b) * (a - ι * b) = a ^ 2 + b ^ 2 := by linear_combination (-b ^ 2) * hι
  have A1 : a + ι * b ≠ 0 := fun h => hab (by rw [← F1, h, zero_mul])
  have A2 : a - ι * b ≠ 0 := fun h => hab (by rw [← F1, h, mul_zero])
  rw [L.fn.tan_eq, s0, c0] at hW
  have D1 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 = (a + ι * b) * (X0 ^ 2 + 1) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹)) := by
    field_simp
    linear_combination (b ^ 2 * X0 ^ 2) * hι
  have D2 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 ≠ 0 := D1 ▸ mul_ne_zero (mul_ne_zero A1 D0) hW
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, mul_assoc (P.pow (c + d * x) m), mul_assoc (a ^ 2 + b ^ 2), x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨d0, m0⟩, A1⟩, ?_⟩
  rw [D1]
  generalize hw : a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹) = W at *
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_03_10Rule017LinearPowerOverLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule017LinearPowerOverLinearInTanReduction.heads rubi04_03_10Rule017LinearPowerOverLinearInTanReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule017LinearPowerOverLinearInTanReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule017LinearPowerOverLinearInTanReduction.heads]) rubi04_03_10Rule017LinearPowerOverLinearInTanReduction (by decide)
      (by decide) (rubi04_03_10Rule017LinearPowerOverLinearInTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule018LinearPowerOverLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule018LinearPowerOverLinearInTanReduction.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule018LinearPowerOverLinearInTanReduction.withImaginaryVariable "ι").body (rubi04_03_10Rule018LinearPowerOverLinearInTanReduction.withImaginaryVariable "ι").result
      (rubi04_03_10Rule018LinearPowerOverLinearInTanReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule018LinearPowerOverLinearInTanReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule018LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, hab, -, hm, d0, a0, b0, f0⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have F1 : (a + ι * b) * (a - ι * b) = a ^ 2 + b ^ 2 := by linear_combination (-b ^ 2) * hι
  have A1 : a + ι * b ≠ 0 := fun h => hab (by rw [← F1, h, zero_mul])
  have A2 : a - ι * b ≠ 0 := fun h => hab (by rw [← F1, h, mul_zero])
  rw [L.fn.tan_eq, s0, c0] at hW
  have D1 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 = (a + ι * b) * (X0 ^ 2 + 1) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹)) := by
    field_simp
    linear_combination (b ^ 2 * X0 ^ 2) * hι
  have D2 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 ≠ 0 := D1 ▸ mul_ne_zero (mul_ne_zero A1 D0) hW
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨d0, m0⟩, A1⟩, ?_⟩
  rw [D1]
  generalize hw : a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹) = W at *
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_03_10Rule018LinearPowerOverLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule018LinearPowerOverLinearInTanReduction.heads rubi04_03_10Rule018LinearPowerOverLinearInTanReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule018LinearPowerOverLinearInTanReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule018LinearPowerOverLinearInTanReduction.heads]) rubi04_03_10Rule018LinearPowerOverLinearInTanReduction (by decide)
      (by decide) (rubi04_03_10Rule018LinearPowerOverLinearInTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting.withImaginaryVariable "ι").body (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting.withImaginaryVariable "ι").result
      (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  obtain ⟨hι, hab, ⟨k, rfl⟩, -, -, -, d0, a0, b0, f0⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  have hW0 := L.pow.ne_zero _ _ hW
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have F1 : (a + ι * b) * (a - ι * b) = a ^ 2 + b ^ 2 := by linear_combination (-b ^ 2) * hι
  have A2 : a - ι * b ≠ 0 := fun h => hab (by rw [← F1, h, mul_zero])
  have eT : (a + b * I.tan (e + f * x)) * (X0 ^ 2 + 1) = a + ι * b + (a - ι * b) * X0 ^ 2 := by
    rw [L.fn.tan_eq, s0, c0]
    field_simp
    ring
  rw [x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  have eD : a ^ 2 + b ^ 2 + (a - ι * b) ^ 2 * X0 ^ 2 = (a - ι * b) * ((a + b * I.tan (e + f * x)) * (X0 ^ 2 + 1)) := by
    rw [eT]
    linear_combination (b ^ 2) * hι
  have D1 := mul_ne_zero A2 (mul_ne_zero hW0 D0)
  have eB : (a - ι * b)⁻¹ - 2 * ι * b * (a ^ 2 + b ^ 2 + (a - ι * b) ^ 2 * X0 ^ 2)⁻¹ = (a + b * I.tan (e + f * x))⁻¹ := by
    rw [eD]
    field_simp
    linear_combination eT
  rw [eB]
  have hn := L.pow.int_defined (a + b * I.tan (e + f * x))⁻¹ (-k) (inv_ne_zero hW0)
  push_cast at hn
  refine ⟨⟨hP, ⟨A2, eD ▸ D1⟩, hn⟩, ?_⟩
  rw [show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]

theorem rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting.heads rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting.heads]) rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting (by decide)
      (by decide) (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end OSR.Rubi
