module

public import OSR.Rubi.Chapter04.Section04_05_01_04.ProofsRules004To007WithPowersOfCotAndLinearInCsc -- shake: keep (proof discovery)
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.ProofsRules012To014WithPowersOfCotAndLinearInCscByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.Rubi.Chapter04.Section04_05_01_04.ProofsRules015To020WithPowersOfCotAndLinearInCsc -- shake: keep (proof discovery)

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.1.4: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.conditions rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.body rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.result
      rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨-, a0⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have S0 := L.fn.csc_ne _ h3
  simp only [L.fn.csc_eq] at h4 ⊢
  have h6 : a + b * (I.sin (c + d * x))⁻¹ =
      (b + a * I.sin (c + d * x)) * (I.sin (c + d * x))⁻¹ := by
    field_simp
    ring
  rw [h6] at h4 ⊢
  have h5 := left_ne_zero_of_mul h4
  generalize I.root (e * I.fn .cot (c + d * x)) 2 = r at *
  generalize I.sin (c + d * x) = s at *
  refine ⟨by tauto, by tauto, ?_⟩
  field_simp
  ring

theorem rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate_holds_real : rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate_holds_complex : rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting.conditions rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting.body rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting.result
      rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hc
  obtain rfl : m = 2 * k := by linear_combination 2 * hk
  have e1 : (2 : 𝕜) * k * 2⁻¹ = k := by field_simp
  obtain ⟨⟨h1, hm⟩, h2, hu⟩ := hF
  have S0 := L.fn.csc_ne _ h2
  have h3 : -1 + I.fn .csc (c + d * x) ^ 2 = I.fn .cot (c + d * x) ^ 2 := by
    have h4 := L.fn.sq (c + d * x)
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -h4
  simp only [e1, h3, L.powDefined_two_mul_int_iff_ne_zero, L.pow_int_defined_iff_ne_zero, L.pow_two_mul_int, L.pow_int] at hm ⊢
  refine ⟨⟨⟨h2, hu⟩, h2, pow_ne_zero 2 hm⟩, ?_⟩
  rw [pow_two, pow_two, mul_zpow]
  ring

theorem rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting.conditions rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting.body rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting.result
      rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, -, -, -, hm⟩ := hc
  obtain rfl : m = ((-2 : ℤ) : 𝕜) := by rw [hm]; push_cast; ring
  have e1 : -(((-2 : ℤ) : 𝕜) * 2⁻¹) = ((1 : ℤ) : 𝕜) := by push_cast; linear_combination L.fn.half
  obtain ⟨⟨h1, hm⟩, h2, hu⟩ := hF
  have S0 := L.fn.csc_ne _ h2
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int] at hm
  have C0 : I.cos (c + d * x) ≠ 0 := by
    rw [L.fn.cot_eq] at hm
    exact left_ne_zero_of_mul hm
  have h3 : -1 + I.fn .sec (c + d * x) ^ 2 = (I.fn .cot (c + d * x) ^ 2)⁻¹ := by
    have h4 := L.fn.sq (c + d * x)
    rw [L.fn.sec_eq, L.fn.cot_eq]
    field_simp
    linear_combination -h4
  simp only [e1, h3, L.pow_int_defined_iff_ne_zero, L.pow_int]
  refine ⟨⟨⟨h2, hu⟩, L.fn.sec_of _ C0, inv_ne_zero (pow_ne_zero 2 hm)⟩, ?_⟩
  rw [zpow_one, zpow_neg, zpow_ofNat, mul_comm]

theorem rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting_holds_complex : rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.conditions rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.body rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.result
      rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨n, rfl⟩, ⟨m, rfl⟩, -⟩ := hc
  simp only [← Int.cast_add, L.pow_int_defined_iff_ne_zero, L.pow_int, L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  obtain ⟨⟨h1, hm⟩, h3, hu⟩ := hF
  have S0 := L.fn.csc_ne _ h3
  have h2 : a + b * (I.sin (c + d * x))⁻¹ =
      (b + a * I.sin (c + d * x)) * (I.sin (c + d * x))⁻¹ := by
    field_simp
    ring
  rw [h2] at hu ⊢
  simp only [mul_zpow, inv_zpow, zpow_add₀ S0]
  have s1 := zpow_ne_zero m S0
  have s2 := zpow_ne_zero n S0
  refine ⟨⟨⟨left_ne_zero_of_mul hm, left_ne_zero_of_mul hu⟩, S0, mul_ne_zero s1 s2⟩, ?_⟩
  field_simp

theorem rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting_holds_real : rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_04Rule005LinearInCscOverCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule005LinearInCscOverCotRewriting.conditions rubi04_05_01_04Rule005LinearInCscOverCotRewriting.body rubi04_05_01_04Rule005LinearInCscOverCotRewriting.result
      rubi04_05_01_04Rule005LinearInCscOverCotRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_04Rule005LinearInCscOverCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  obtain ⟨h1, h3, h4⟩ := hF
  have S0 := L.fn.csc_ne _ h1
  have C0 := left_ne_zero_of_mul h4
  refine ⟨C0, ?_⟩
  field_simp
  ring

theorem rubi04_05_01_04Rule005LinearInCscOverCotRewriting_holds_real : rubi04_05_01_04Rule005LinearInCscOverCotRewriting.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule005LinearInCscOverCotRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_04Rule005LinearInCscOverCotRewriting_holds_complex : rubi04_05_01_04Rule005LinearInCscOverCotRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule005LinearInCscOverCotRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
