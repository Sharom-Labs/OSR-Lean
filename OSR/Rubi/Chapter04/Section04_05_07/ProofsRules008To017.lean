module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.ProofsRules008To025
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.7: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting.conditions rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting.body rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting.result
      rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨n, rfl⟩, ⟨p, rfl⟩, d0, -⟩ := hc
  obtain ⟨hR, hu⟩ := hF
  have e1 : (n : 𝕜) * p = ((n * p : ℤ) : 𝕜) := by push_cast; ring
  have R0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hR)
  have h0 := L.pow.ne_zero _ _ hR
  simp only [e1, sub_eq_add_neg, L.powDefined_add_neg_int_iff, L.pow_add_neg_int h0, L.pow_int_defined_iff_ne_zero, L.pow_int] at hu ⊢
  have T0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero R0
  have h1 : I.cos (e + f * x) * I.fn .sec (e + f * x) = 1 := by
    rw [L.fn.sec_eq, mul_inv_cancel₀ R0]
  have h2 : a + b * I.fn .sec (e + f * x) ^ n = (b + a * I.cos (e + f * x) ^ n) * I.fn .sec (e + f * x) ^ n := by
    have h3 : I.cos (e + f * x) ^ n * I.fn .sec (e + f * x) ^ n = 1 := by rw [← mul_zpow, h1, one_zpow]
    linear_combination -a * h3
  rw [h2] at hu ⊢
  replace hu := hu.2
  have h4 := left_ne_zero_of_mul hu
  have h5 : (d * I.cos (e + f * x)) ^ (n * p) * (I.fn .sec (e + f * x) ^ n) ^ p = d ^ (n * p) := by
    rw [← zpow_mul, ← mul_zpow, mul_assoc, h1, mul_one]
  have h6 := zpow_ne_zero (n * p) h0
  have h7 := zpow_ne_zero (n * p) d0
  refine ⟨⟨hR, R0, h4⟩, d0, ?_⟩
  rw [mul_zpow (b + a * _), ← h5]
  field_simp

theorem rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting_holds_real : rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting.HoldsForAllExponents .real :=
  rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting_holds_complex : rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy.conditions rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy.body rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy.result
      rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨-, a0, -⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  rw [L.fn.sec_eq] at hu ⊢
  have h1 : a + b * (I.cos (e + f * x))⁻¹ ^ 2 =
      (b + a * I.cos (e + f * x) ^ 2) * ((I.cos (e + f * x))⁻¹ ^ 2) := by
    field_simp
    ring
  rw [h1] at hu ⊢
  have h2 := left_ne_zero_of_mul hu
  refine ⟨h2, by tauto, ?_⟩
  generalize I.cos (e + f * x) = t at *
  field_simp
  ring

theorem rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy_holds_real : rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy.HoldsForAllExponents .real :=
  rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy_holds_complex : rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.conditions rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.body rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.result
      rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨-, a0⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  rw [L.fn.sec_eq] at hu ⊢
  have h1 : a + b * (I.cos (e + f * x))⁻¹ ^ 2 =
      (b + a * I.cos (e + f * x) ^ 2) * ((I.cos (e + f * x))⁻¹ ^ 2) := by
    field_simp
    ring
  rw [h1] at hu ⊢
  have h2 := left_ne_zero_of_mul hu
  refine ⟨h2, by tauto, ?_⟩
  generalize I.cos (e + f * x) = t at *
  field_simp
  ring

theorem rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate_holds_real : rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate_holds_complex : rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
