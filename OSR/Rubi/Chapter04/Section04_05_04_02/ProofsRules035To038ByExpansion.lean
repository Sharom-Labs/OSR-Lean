module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_02.StatedRules001To044
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.4.2: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion.conditions rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion.body rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion.result
      rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "d" = d, env "a" = a, env "b" = b at *
  have S0 : I.fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero (L.fn.csc_ne _ (by tauto))
  have d0 : d ≠ 0 := by tauto
  have h32 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) 1 (L.root_pow _ _ (by tauto) (mul_ne_zero d0 S0))
    (by push_cast; linear_combination L.fn.half) rfl
  rw [zpow_one] at h32
  have h33 := L.root_ne_zero (u := d * I.fn .csc (e + f * x)) (by tauto) (mul_ne_zero d0 S0)
  rw [h32.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (d * σ) (by assumption)
  generalize I.root (d * σ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion_holds_real : rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion_holds_complex : rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule035QuadraticInCscOverProductOfSqrtCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion.conditions rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion.body rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion.result
      rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "d" = d, env "a" = a, env "b" = b at *
  have S0 : I.fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero (L.fn.csc_ne _ (by tauto))
  have d0 : d ≠ 0 := by tauto
  have h32 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) 1 (L.root_pow _ _ (by tauto) (mul_ne_zero d0 S0))
    (by push_cast; linear_combination L.fn.half) rfl
  rw [zpow_one] at h32
  have h33 := L.root_ne_zero (u := d * I.fn .csc (e + f * x)) (by tauto) (mul_ne_zero d0 S0)
  rw [h32.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (d * σ) (by assumption)
  generalize I.root (d * σ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion_holds_real : rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion_holds_complex : rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule036QuadraticBinomialInCscOverProductOfSqrtCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.conditions rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.body rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.result
      rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "d" = d, env "a" = a, env "b" = b at *
  have S0 : I.fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero (L.fn.csc_ne _ (by tauto))
  have d0 : d ≠ 0 := by tauto
  have h32 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) 1 (L.root_pow _ _ (by tauto) (mul_ne_zero d0 S0))
    (by push_cast; linear_combination L.fn.half) rfl
  rw [zpow_one] at h32
  have h33 := L.root_ne_zero (u := d * I.fn .csc (e + f * x)) (by tauto) (mul_ne_zero d0 S0)
  rw [h32.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (d * σ) (by assumption)
  generalize I.root (d * σ) 2 = r1 at *
  have q2 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_real : rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule037QuadraticInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.conditions rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.body rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.result
      rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "d" = d, env "a" = a, env "b" = b at *
  have S0 : I.fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero (L.fn.csc_ne _ (by tauto))
  have d0 : d ≠ 0 := by tauto
  have h32 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) 1 (L.root_pow _ _ (by tauto) (mul_ne_zero d0 S0))
    (by push_cast; linear_combination L.fn.half) rfl
  rw [zpow_one] at h32
  have h33 := L.root_ne_zero (u := d * I.fn .csc (e + f * x)) (by tauto) (mul_ne_zero d0 S0)
  rw [h32.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (d * σ) (by assumption)
  generalize I.root (d * σ) 2 = r1 at *
  have q2 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_real : rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule038QuadraticBinomialInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
