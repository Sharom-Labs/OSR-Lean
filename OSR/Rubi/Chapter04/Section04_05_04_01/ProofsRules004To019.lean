module

public import OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules004To005OfCscPowerAndQuadraticBinomialInCsc -- shake: keep (proof discovery)
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules007To008OfQuadraticInCsc
public import OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules009To010OfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules017To019WithPowersOfLinearInCsc -- shake: keep (proof discovery)
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.4.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.conditions rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.body rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.result
      rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a, env "b" = b at *
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  field_simp
  ring1

theorem rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate_holds_real : rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate_holds_complex : rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.result
      rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a, env "b" = b at *
  refine ⟨by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  ring1

theorem rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.result
      rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  refine ⟨by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  ring1

theorem rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting.conditions rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting.body rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting.result
      rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "A" = A, env "C" = C at *
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hc
  obtain rfl : m = ((2 * k - 1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination 2 * hk - (m + 1) * L.fn.half
  obtain ⟨h1, -⟩ := hF
  have S0 := L.fn.csc_ne _ h1.1
  have h2 : ((2 * k - 1 : ℤ) : 𝕜) + 2 = ((2 * k - 1 + 2 : ℤ) : 𝕜) := by push_cast; ring
  have h3 := zpow_ne_zero (2 * k - 1) S0
  simp only [h2, L.pow_int_defined_iff_ne_zero, L.pow_int, L.fn.csc_eq, inv_zpow, zpow_add₀ S0, zpow_ofNat]
  refine ⟨⟨S0, mul_ne_zero h3 (pow_ne_zero 2 S0)⟩, ?_⟩
  generalize I.sin (e + f * x) ^ (2 * k - 1) = u at *
  field_simp
  ring

theorem rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting_holds_real : rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting_holds_complex : rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.conditions rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.body rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.result
      rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "C" = C at *
  have hs : I.fnDefined .csc (e + f * x) := by tauto
  have ht := L.fn.cot_of _ (L.fn.csc_ne _ hs)
  have f1 := FunctionHasDerivativeAt.csc L.fn hs rfl
  have f2 := FunctionHasDerivativeAt.cot L.fn ht rfl
  have h1 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    have h2 := L.fn.sq (e + f * x)
    have S0 := L.fn.csc_ne _ hs
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -h2
  refine ⟨⟨hs, hs⟩, ⟨⟨⟨hs, ht⟩, hc⟩, fun _ => f1, fun _ => f2⟩, ?_⟩
  clear f1 f2
  generalize I.fn .csc (e + f * x) = σ at *
  generalize I.fn .cot (e + f * x) = τ at *
  field_simp
  linear_combination (-2 * b * C * σ) * h1

theorem rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result
      rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "A" = A, env "C" = C at *
  have hs : I.fnDefined .csc (e + f * x) := by tauto
  have ht := L.fn.cot_of _ (L.fn.csc_ne _ hs)
  have f1 := FunctionHasDerivativeAt.csc L.fn hs rfl
  have f2 := FunctionHasDerivativeAt.cot L.fn ht rfl
  have h1 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    have h2 := L.fn.sq (e + f * x)
    have S0 := L.fn.csc_ne _ hs
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -h2
  refine ⟨⟨hs, hs⟩, ⟨⟨⟨hs, ht⟩, hc⟩, fun _ => f1, fun _ => f2⟩, ?_⟩
  clear f1 f2
  generalize I.fn .csc (e + f * x) = σ at *
  generalize I.fn .cot (e + f * x) = τ at *
  field_simp
  linear_combination (-2 * b * C * σ) * h1

theorem rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
