module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialForm
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.10: reductions through a complex exponential, over ℂ -/

noncomputable section

namespace OSR.Rubi

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").conditions
      (rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").body (rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").result
      (rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "fz" = fz, env "ι" = ι at *
  obtain ⟨hι, hab, -, hm, d0, a0, b0, f0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * (0 + fz * ι) * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * (0 + fz * ι) * x) rfl
  have c0 := E0.cos (e + f * (0 + fz * ι) * x) rfl
  have x0 := E0.exp (-1) (-(ι * e) + f * fz * x) (by push_cast; linear_combination (f*fz*x) * hι)
  have x1 := E0.exp (-2) (2 * (-(ι * e) + f * fz * x)) (by push_cast; linear_combination (2*f*fz*x) * hι)
  rw [s0] at hW ⊢
  rw [x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  have D : -(ι * b) + 2 * a * X0⁻¹ + ι * b * (X0 ^ 2)⁻¹ = 2 * X0⁻¹ * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; ring
  rw [D]
  generalize a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹) = W at *
  refine ⟨⟨hP, mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero X00)) hW⟩, ?_⟩
  field_simp

theorem rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting.heads rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting.heads]) rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting (by decide)
      (by decide) (rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").conditions
      (rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").body (rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").result
      (rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, hab, -, hm, d0, a0, b0, f0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (1) (ι * (e + f * x)) (by push_cast; ring)
  have x1 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  rw [s0] at hW ⊢
  rw [x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  have D : ι * b + 2 * a * X0 - ι * b * X0 ^ 2 = 2 * X0 * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; ring
  rw [D]
  generalize a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹) = W at *
  refine ⟨⟨hP, mul_ne_zero (mul_ne_zero two_ne_zero X00) hW⟩, ?_⟩
  field_simp

theorem rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting.heads rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting.heads]) rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting (by decide)
      (by decide) (rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_01_10Rule012LinearPowerTimesSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_10Rule012LinearPowerTimesSinExpansion.withImaginaryVariable "ι").conditions
      (rubi04_01_10Rule012LinearPowerTimesSinExpansion.withImaginaryVariable "ι").body (rubi04_01_10Rule012LinearPowerTimesSinExpansion.withImaginaryVariable "ι").result
      (rubi04_01_10Rule012LinearPowerTimesSinExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_10Rule012LinearPowerTimesSinExpansion.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_10Rule012LinearPowerTimesSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "k" = k, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, -⟩ := hc
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + k * I.pi + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * x) rfl
  have x0 := E0.exp_mul L (-1) (-(ι * k * I.pi)) (-(ι * (e + f * x))) (by push_cast; ring)
  have x1 := E0.exp_mul L (1) (ι * k * I.pi) (ι * (e + f * x)) (by push_cast; ring)
  refine ⟨hF, ?_⟩
  rw [s0, mul_assoc (P.pow (c + d * x) m), mul_assoc (P.pow (c + d * x) m), x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  ring

theorem rubi04_01_10Rule012LinearPowerTimesSinExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule012LinearPowerTimesSinExpansion.heads rubi04_01_10Rule012LinearPowerTimesSinExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule012LinearPowerTimesSinExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_10Rule012LinearPowerTimesSinExpansion.heads]) rubi04_01_10Rule012LinearPowerTimesSinExpansion (by decide)
      (by decide) (rubi04_01_10Rule012LinearPowerTimesSinExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end OSR.Rubi
