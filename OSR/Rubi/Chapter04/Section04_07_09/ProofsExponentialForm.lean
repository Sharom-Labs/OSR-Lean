module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialForm

@[expose] public section

/-! # Rubi section 4.7.9: reductions through a complex exponential, over ℂ -/

noncomputable section

namespace OSR.Rubi
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule043SinTimesTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule043SinTimesTanRewriting.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule043SinTimesTanRewriting.withImaginaryVariable "ι").body (rubi04_07_09Rule043SinTimesTanRewriting.withImaginaryVariable "ι").result
      (rubi04_07_09Rule043SinTimesTanRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule043SinTimesTanRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule043SinTimesTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "ι" = ι at *
  obtain ⟨hι, -, -, -⟩ := hc
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (2) (2 * ι * (c + d * x)) (by push_cast; ring)
  have h0 := L.fn.tan_ne _ hF
  rw [c1] at h0
  have D0 : 1 + X1 ^ 2 ≠ 0 := fun h => h0 (by field_simp; linear_combination (1) * h)
  have D1 : X1 ^ 2 + 1 ≠ 0 := fun h => D0 (by linear_combination h)
  simp only [L.fn.tan_eq, s0, c0, s1, c1, x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨D0, ?_⟩
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule043SinTimesTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule043SinTimesTanRewriting.heads rubi04_07_09Rule043SinTimesTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule043SinTimesTanRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule043SinTimesTanRewriting.heads]) rubi04_07_09Rule043SinTimesTanRewriting (by decide)
      (by decide) (rubi04_07_09Rule043SinTimesTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_07_09Rule044CosTimesCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule044CosTimesCotRewriting.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule044CosTimesCotRewriting.withImaginaryVariable "ι").body (rubi04_07_09Rule044CosTimesCotRewriting.withImaginaryVariable "ι").result
      (rubi04_07_09Rule044CosTimesCotRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule044CosTimesCotRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule044CosTimesCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "ι" = ι at *
  obtain ⟨hι, -, -, -⟩ := hc
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (2) (2 * ι * (c + d * x)) (by push_cast; ring)
  have h0 := L.fn.cot_ne _ hF
  rw [s1] at h0
  have D0 : 1 - X1 ^ 2 ≠ 0 := fun h => h0 (by field_simp; linear_combination (ι * 1) * h)
  have D1 : X1 ^ 2 - 1 ≠ 0 := fun h => D0 (by linear_combination -h)
  simp only [L.fn.cot_eq, s0, c0, s1, c1, x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨D0, ?_⟩
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule044CosTimesCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule044CosTimesCotRewriting.heads rubi04_07_09Rule044CosTimesCotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule044CosTimesCotRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule044CosTimesCotRewriting.heads]) rubi04_07_09Rule044CosTimesCotRewriting (by decide)
      (by decide) (rubi04_07_09Rule044CosTimesCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_07_09Rule045SinTimesCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule045SinTimesCotRewriting.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule045SinTimesCotRewriting.withImaginaryVariable "ι").body (rubi04_07_09Rule045SinTimesCotRewriting.withImaginaryVariable "ι").result
      (rubi04_07_09Rule045SinTimesCotRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule045SinTimesCotRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule045SinTimesCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "ι" = ι at *
  obtain ⟨hι, -, -, -⟩ := hc
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (2) (2 * ι * (c + d * x)) (by push_cast; ring)
  have h0 := L.fn.cot_ne _ hF
  rw [s1] at h0
  have D0 : 1 - X1 ^ 2 ≠ 0 := fun h => h0 (by field_simp; linear_combination (ι * 1) * h)
  have D1 : X1 ^ 2 - 1 ≠ 0 := fun h => D0 (by linear_combination -h)
  simp only [L.fn.cot_eq, s0, c0, s1, c1, x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨D0, ?_⟩
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule045SinTimesCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule045SinTimesCotRewriting.heads rubi04_07_09Rule045SinTimesCotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule045SinTimesCotRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule045SinTimesCotRewriting.heads]) rubi04_07_09Rule045SinTimesCotRewriting (by decide)
      (by decide) (rubi04_07_09Rule045SinTimesCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_07_09Rule046CosTimesTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule046CosTimesTanRewriting.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule046CosTimesTanRewriting.withImaginaryVariable "ι").body (rubi04_07_09Rule046CosTimesTanRewriting.withImaginaryVariable "ι").result
      (rubi04_07_09Rule046CosTimesTanRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule046CosTimesTanRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule046CosTimesTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "ι" = ι at *
  obtain ⟨hι, -, -, -⟩ := hc
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (2) (2 * ι * (c + d * x)) (by push_cast; ring)
  have h0 := L.fn.tan_ne _ hF
  rw [c1] at h0
  have D0 : 1 + X1 ^ 2 ≠ 0 := fun h => h0 (by field_simp; linear_combination (1) * h)
  have D1 : X1 ^ 2 + 1 ≠ 0 := fun h => D0 (by linear_combination h)
  simp only [L.fn.tan_eq, s0, c0, s1, c1, x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨D0, ?_⟩
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule046CosTimesTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule046CosTimesTanRewriting.heads rubi04_07_09Rule046CosTimesTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule046CosTimesTanRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule046CosTimesTanRewriting.heads]) rubi04_07_09Rule046CosTimesTanRewriting (by decide)
      (by decide) (rubi04_07_09Rule046CosTimesTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").body (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").result
      (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [s0] at hW
  have D1 : (a - ι * b * X0) ^ 2 = (-2 * ι * b * X0) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; linear_combination hab + (b ^ 2) * hι
  have D2 : a - ι * b * X0 ≠ 0 := fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00) hW (by rw [← D1, h]; ring)
  have W2 : (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹))⁻¹ = (-2 * ι * b * X0) * ((a - ι * b * X0) ^ 2)⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00)]
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction.heads rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction.heads]) rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction (by decide)
      (by decide) (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E))⟩

theorem rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").body (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").result
      (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [c0] at hW
  have D1 : (a + b * X0) ^ 2 = (2 * b * X0) * (a + b * ((X0 + X0⁻¹) * 2⁻¹)) := by field_simp; linear_combination hab
  have D2 : a + b * X0 ≠ 0 := fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00) hW (by rw [← D1, h]; ring)
  have W2 : (a + b * ((X0 + X0⁻¹) * 2⁻¹))⁻¹ = (2 * b * X0) * ((a + b * X0) ^ 2)⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00)]
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction.heads rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction.heads]) rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction (by decide)
      (by decide) (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E))⟩

theorem rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").body (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").result
      (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [s0] at hW
  have hr := (L.root_of_pos _ hab).1
  have hR := L.root_sq _ hr
  generalize I.root (a ^ 2 - b ^ 2) 2 = R at *
  have D1 : (a - R - ι * b * X0) * (a + R - ι * b * X0) = (-2 * ι * b * X0) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00) hW)
  have W2 : (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹))⁻¹ = (-2 * ι * b * X0) * ((a - R - ι * b * X0) * (a + R - ι * b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00)]
  obtain ⟨u, hu⟩ : ∃ u, a - R - ι * b * X0 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, a + R - ι * b * X0 = v := ⟨_, rfl⟩
  have key : b * X0 * (u + v) - ι * u * v = -ι * b ^ 2 * (X0 ^ 2 + 1) := by rw [← hu, ← hv]; linear_combination (-X0 ^ 2 * b ^ 2 * ι + 2 * X0 * a * b) * hι + ι * hR
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  rw [hu] at D2 ⊢
  rw [hv] at D3 ⊢
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction.heads rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction.heads]) rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction (by decide)
      (by decide) (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E))⟩

theorem rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").body (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").result
      (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [c0] at hW
  have hr := (L.root_of_pos _ hab).1
  have hR := L.root_sq _ hr
  generalize I.root (a ^ 2 - b ^ 2) 2 = R at *
  have D1 : (a - R + b * X0) * (a + R + b * X0) = (2 * b * X0) * (a + b * ((X0 + X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00) hW)
  have W2 : (a + b * ((X0 + X0⁻¹) * 2⁻¹))⁻¹ = (2 * b * X0) * ((a - R + b * X0) * (a + R + b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00)]
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction.heads rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction.heads]) rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction (by decide)
      (by decide) (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E))⟩

theorem rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) (S2 : I.lt 0 2) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").body (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").result
      (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [s0] at hW
  have hr : I.rootDefined (-a ^ 2 + b ^ 2) 2 := by
    have := (L.root_of_pos _ (S.neg_mul_pos 2 _ S2 hab).1).1
    rwa [neg_sub, sub_eq_neg_add] at this
  have hR := L.root_sq _ hr
  generalize I.root (-a ^ 2 + b ^ 2) 2 = R at *
  have D1 : (ι * a - R + b * X0) * (ι * a + R + b * X0) = (2 * ι * b * X0) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ι0) b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ι0) b0) X00) hW)
  have W2 : (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹))⁻¹ = (2 * ι * b * X0) * ((ι * a - R + b * X0) * (ι * a + R + b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ι0) b0) X00)]
  obtain ⟨u, hu⟩ : ∃ u, ι * a - R + b * X0 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, ι * a + R + b * X0 = v := ⟨_, rfl⟩
  have key : b * X0 * (u + v) - u * v = b ^ 2 * (X0 ^ 2 + 1) := by rw [← hu, ← hv]; grind
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  rw [hu] at D2 ⊢
  rw [hv] at D3 ⊢
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction.heads rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction.heads]) rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction (by decide)
      (by decide) (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (by simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]))⟩

theorem rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) (S2 : I.lt 0 2) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").body (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").result
      (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [c0] at hW
  have hr : I.rootDefined (-a ^ 2 + b ^ 2) 2 := by
    have := (L.root_of_pos _ (S.neg_mul_pos 2 _ S2 hab).1).1
    rwa [neg_sub, sub_eq_neg_add] at this
  have hR := L.root_sq _ hr
  generalize I.root (-a ^ 2 + b ^ 2) 2 = R at *
  have D1 : (ι * a - R + ι * b * X0) * (ι * a + R + ι * b * X0) = (-2 * b * X0) * (a + b * ((X0 + X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) b0) X00) hW)
  have W2 : (a + b * ((X0 + X0⁻¹) * 2⁻¹))⁻¹ = (-2 * b * X0) * ((ι * a - R + ι * b * X0) * (ι * a + R + ι * b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) b0) X00)]
  obtain ⟨u, hu⟩ : ∃ u, ι * a - R + ι * b * X0 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, ι * a + R + ι * b * X0 = v := ⟨_, rfl⟩
  have key : b * X0 * (u + v) + ι * u * v = ι * b ^ 2 * (X0 ^ 2 - 1) := by rw [← hu, ← hv]; linear_combination (X0 ^ 2 * b ^ 2 * ι + 2 * X0 * a * b * ι + a ^ 2 * ι) * hι - ι * hR
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  rw [hu] at D2 ⊢
  rw [hv] at D3 ⊢
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction.heads rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction.heads]) rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction (by decide)
      (by decide) (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (by simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]))⟩

theorem rubi04_07_09Rule039TwoSinPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (S : PositiveScaleLaws I P) (S2 : I.lt 0 2) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule039TwoSinPowersRewriting.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule039TwoSinPowersRewriting.withImaginaryVariable "ι").body (rubi04_07_09Rule039TwoSinPowersRewriting.withImaginaryVariable "ι").result
      (rubi04_07_09Rule039TwoSinPowersRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule039TwoSinPowersRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule039TwoSinPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  obtain ⟨hι, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x1 := E1.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have b0 : (ι * X0⁻¹ - ι * X0) = 2 * I.sin (a + b * x) := by rw [s0]; ring
  have b1 : (ι * X1⁻¹ - ι * X1) = 2 * I.sin (c + d * x) := by rw [s1]; ring
  rw [x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b0, b1]
  have e2 := S.scale 2 _ q (.inr S2) two_ne_zero hq
  have n0 := L.pow.ne_zero _ _ hp
  have n1 := L.pow.int_defined _ k (mul_ne_zero two_ne_zero n0)
  obtain ⟨t0, r2⟩ := L.alg.mul_base 2 _ q (.inr S2) e2 hq
  obtain ⟨t1, t2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 k ((k : 𝕜) + q) t0 t0 (by push_cast; ring)
  refine ⟨⟨⟨X10, e2⟩, ⟨X00, n1⟩⟩, ⟨t1, L.alg.ne_zero _ _ t1⟩, ?_⟩
  rw [r2, t2]
  simp only [L.pow.pow_int, mul_zpow, zpow_one, zpow_zero, mul_one]
  have n2 := L.alg.ne_zero _ _ t0
  have n3 := zpow_ne_zero k (two_ne_zero (α := 𝕜))
  field_simp

theorem rubi04_07_09Rule039TwoSinPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule039TwoSinPowersRewriting.heads rubi04_07_09Rule039TwoSinPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule039TwoSinPowersRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule039TwoSinPowersRewriting.heads]) rubi04_07_09Rule039TwoSinPowersRewriting (by decide)
      (by decide) (rubi04_07_09Rule039TwoSinPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (by simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]))⟩

theorem rubi04_07_09Rule040TwoCosPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (S : PositiveScaleLaws I P) (S2 : I.lt 0 2) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule040TwoCosPowersRewriting.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule040TwoCosPowersRewriting.withImaginaryVariable "ι").body (rubi04_07_09Rule040TwoCosPowersRewriting.withImaginaryVariable "ι").result
      (rubi04_07_09Rule040TwoCosPowersRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule040TwoCosPowersRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule040TwoCosPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  obtain ⟨hι, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (-1) (-(ι * (c + d * x))) (by push_cast; ring)
  have x3 := E1.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have b0 : (X0⁻¹ + X0) = 2 * I.cos (a + b * x) := by rw [c0]; ring
  have b1 : (X1⁻¹ + X1) = 2 * I.cos (c + d * x) := by rw [c1]; ring
  rw [x0, x1, x2, x3]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b0, b1]
  have e2 := S.scale 2 _ q (.inr S2) two_ne_zero hq
  have n0 := L.pow.ne_zero _ _ hp
  have n1 := L.pow.int_defined _ k (mul_ne_zero two_ne_zero n0)
  obtain ⟨t0, r2⟩ := L.alg.mul_base 2 _ q (.inr S2) e2 hq
  obtain ⟨t1, t2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 k ((k : 𝕜) + q) t0 t0 (by push_cast; ring)
  refine ⟨⟨e2, n1⟩, ⟨t1, L.alg.ne_zero _ _ t1⟩, ?_⟩
  rw [r2, t2]
  simp only [L.pow.pow_int, mul_zpow, zpow_one, zpow_zero, mul_one]
  have n2 := L.alg.ne_zero _ _ t0
  have n3 := zpow_ne_zero k (two_ne_zero (α := 𝕜))
  field_simp

theorem rubi04_07_09Rule040TwoCosPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule040TwoCosPowersRewriting.heads rubi04_07_09Rule040TwoCosPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule040TwoCosPowersRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule040TwoCosPowersRewriting.heads]) rubi04_07_09Rule040TwoCosPowersRewriting (by decide)
      (by decide) (rubi04_07_09Rule040TwoCosPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (by simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]))⟩

theorem rubi04_07_09Rule041SinPowerTimesCosPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (S : PositiveScaleLaws I P) (S2 : I.lt 0 2) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.withImaginaryVariable "ι").body (rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.withImaginaryVariable "ι").result
      (rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule041SinPowerTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  obtain ⟨hι, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x1 := E1.exp (-1) (-(ι * (c + d * x))) (by push_cast; ring)
  have x2 := E1.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have b0 : (ι * X0⁻¹ - ι * X0) = 2 * I.sin (a + b * x) := by rw [s0]; ring
  have b1 : (X1⁻¹ + X1) = 2 * I.cos (c + d * x) := by rw [c1]; ring
  rw [x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b0, b1]
  have e2 := S.scale 2 _ q (.inr S2) two_ne_zero hq
  have n0 := L.pow.ne_zero _ _ hp
  have n1 := L.pow.int_defined _ k (mul_ne_zero two_ne_zero n0)
  obtain ⟨t0, r2⟩ := L.alg.mul_base 2 _ q (.inr S2) e2 hq
  obtain ⟨t1, t2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 k ((k : 𝕜) + q) t0 t0 (by push_cast; ring)
  refine ⟨⟨e2, ⟨X00, n1⟩⟩, ⟨t1, L.alg.ne_zero _ _ t1⟩, ?_⟩
  rw [r2, t2]
  simp only [L.pow.pow_int, mul_zpow, zpow_one, zpow_zero, mul_one]
  have n2 := L.alg.ne_zero _ _ t0
  have n3 := zpow_ne_zero k (two_ne_zero (α := 𝕜))
  field_simp

theorem rubi04_07_09Rule041SinPowerTimesCosPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.heads rubi04_07_09Rule041SinPowerTimesCosPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.heads]) rubi04_07_09Rule041SinPowerTimesCosPowerRewriting (by decide)
      (by decide) (rubi04_07_09Rule041SinPowerTimesCosPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (by simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]))⟩

theorem rubi04_07_09Rule042CosPowerTimesSinPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (S : PositiveScaleLaws I P) (S2 : I.lt 0 2) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.withImaginaryVariable "ι").body (rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.withImaginaryVariable "ι").result
      (rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule042CosPowerTimesSinPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  obtain ⟨hι, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (a + b * x) rfl
  have c1 := E1.cos (a + b * x) rfl
  have x1 := E1.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x2 := E1.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  have b0 : (ι * X0⁻¹ - ι * X0) = 2 * I.sin (c + d * x) := by rw [s0]; ring
  have b1 : (X1⁻¹ + X1) = 2 * I.cos (a + b * x) := by rw [c1]; ring
  rw [x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b1, b0]
  have e2 := S.scale 2 _ q (.inr S2) two_ne_zero hq
  have n0 := L.pow.ne_zero _ _ hp
  have n1 := L.pow.int_defined _ k (mul_ne_zero two_ne_zero n0)
  obtain ⟨t0, r2⟩ := L.alg.mul_base 2 _ q (.inr S2) e2 hq
  obtain ⟨t1, t2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 k ((k : 𝕜) + q) t0 t0 (by push_cast; ring)
  refine ⟨⟨⟨X00, e2⟩, n1⟩, ⟨t1, L.alg.ne_zero _ _ t1⟩, ?_⟩
  rw [r2, t2]
  simp only [L.pow.pow_int, mul_zpow, zpow_one, zpow_zero, mul_one]
  have n2 := L.alg.ne_zero _ _ t0
  have n3 := zpow_ne_zero k (two_ne_zero (α := 𝕜))
  field_simp

theorem rubi04_07_09Rule042CosPowerTimesSinPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.heads rubi04_07_09Rule042CosPowerTimesSinPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.heads]) rubi04_07_09Rule042CosPowerTimesSinPowerRewriting (by decide)
      (by decide) (rubi04_07_09Rule042CosPowerTimesSinPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (by simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]))⟩

end OSR.Rubi
