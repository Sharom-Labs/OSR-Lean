module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules009To046AndUnreleasedRules045To046
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Toolkit.ExponentialForm
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.7.7: reductions through a complex exponential, over ℂ -/

noncomputable section

namespace OSR.Rubi
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_07Rule011ExpTimesTanPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_07Rule011ExpTimesTanPowerRewriting.withImaginaryVariable "ι").conditions
      (rubi04_07_07Rule011ExpTimesTanPowerRewriting.withImaginaryVariable "ι").body (rubi04_07_07Rule011ExpTimesTanPowerRewriting.withImaginaryVariable "ι").result
      (rubi04_07_07Rule011ExpTimesTanPowerRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_07Rule011ExpTimesTanPowerRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_07Rule011ExpTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n, env "ι" = ι at *
  obtain ⟨hι, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (d + e * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (d + e * x) rfl
  have c0 := E0.cos (d + e * x) rfl
  have x0 := E0.exp (2) (2 * ι * (d + e * x)) (by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  have hW0 := L.pow.ne_zero _ _ hW
  rw [c0] at h0
  have D0 : 1 + X0 ^ 2 ≠ 0 := fun h => h0 (by field_simp; linear_combination (1) * h)
  have eT : I.tan (d + e * x) = (ι) * (1 - X0 ^ 2) * (1 + X0 ^ 2)⁻¹ := by
    rw [L.fn.tan_eq, s0, c0] at *
    field_simp
    grind
  have D1 : 1 - X0 ^ 2 ≠ 0 := fun h => hW0 (by rw [eT, h]; ring)
  rw [eT, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  simp only [L.pow.pow_int]
  refine ⟨⟨⟨hP, L.pow.int_defined _ _ D1⟩, L.pow.int_defined _ _ D0, zpow_ne_zero _ D0⟩, L.pow.int_defined _ _ ι0, ?_⟩
  rw [mul_zpow, mul_zpow, inv_zpow]
  ring

theorem rubi04_07_07Rule011ExpTimesTanPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule011ExpTimesTanPowerRewriting.heads rubi04_07_07Rule011ExpTimesTanPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule011ExpTimesTanPowerRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_07Rule011ExpTimesTanPowerRewriting.heads]) rubi04_07_07Rule011ExpTimesTanPowerRewriting (by decide)
      (by decide) (rubi04_07_07Rule011ExpTimesTanPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_07_07Rule012ExpTimesCotPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_07Rule012ExpTimesCotPowerRewriting.withImaginaryVariable "ι").conditions
      (rubi04_07_07Rule012ExpTimesCotPowerRewriting.withImaginaryVariable "ι").body (rubi04_07_07Rule012ExpTimesCotPowerRewriting.withImaginaryVariable "ι").result
      (rubi04_07_07Rule012ExpTimesCotPowerRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_07Rule012ExpTimesCotPowerRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_07Rule012ExpTimesCotPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n, env "ι" = ι at *
  obtain ⟨hι, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (d + e * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (d + e * x) rfl
  have c0 := E0.cos (d + e * x) rfl
  have x0 := E0.exp (2) (2 * ι * (d + e * x)) (by push_cast; ring)
  have h0 := L.fn.cot_ne _ hT
  have hW0 := L.pow.ne_zero _ _ hW
  rw [s0] at h0
  have D0 : 1 - X0 ^ 2 ≠ 0 := fun h => h0 (by field_simp; linear_combination (ι) * h)
  have eT : I.fn .cot (d + e * x) = (-ι) * (1 + X0 ^ 2) * (1 - X0 ^ 2)⁻¹ := by
    rw [L.fn.cot_eq, s0, c0] at *
    field_simp
    grind
  have D1 : 1 + X0 ^ 2 ≠ 0 := fun h => hW0 (by rw [eT, h]; ring)
  rw [eT, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  simp only [L.pow.pow_int]
  refine ⟨⟨⟨hP, L.pow.int_defined _ _ D1⟩, L.pow.int_defined _ _ D0, zpow_ne_zero _ D0⟩, L.pow.int_defined _ _ (neg_ne_zero.2 ι0), ?_⟩
  rw [mul_zpow, mul_zpow, inv_zpow]
  ring

theorem rubi04_07_07Rule012ExpTimesCotPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule012ExpTimesCotPowerRewriting.heads rubi04_07_07Rule012ExpTimesCotPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule012ExpTimesCotPowerRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_07Rule012ExpTimesCotPowerRewriting.heads]) rubi04_07_07Rule012ExpTimesCotPowerRewriting (by decide)
      (by decide) (rubi04_07_07Rule012ExpTimesCotPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end OSR.Rubi
