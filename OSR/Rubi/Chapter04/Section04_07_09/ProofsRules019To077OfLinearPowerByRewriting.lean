module

public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules018To020OfLinearPowerByExpansion -- shake: keep (proof discovery)
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules021To022OfLinearPowerByExpansion
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules031To032OfLinearPowerByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule079LinearTimesLinearInCosOverSquareOfLinearInCosReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules053To075ByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules076To078WithPowersOfLinear -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules080To081OfXSquaredByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules082To084WithPowersOfX -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules085To086OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules087To088OfPowersOfTrigFunctionsAndXPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules089To093ByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules096To098OfTwoSecsCscsOrTans -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules099To100OfTwoCotsAndOfLinearInCosAndSinOfFunction -- shake: keep (proof discovery)

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.7.9: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.conditions rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.body rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.result
      rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨-, -, h0, -⟩ := hc
  obtain ⟨⟨hm, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  have h1 : I.fn .sec (c + d * x) ^ 2 * (1 - I.sin (c + d * x) ^ 2) = 1 := by
    have h2 := L.fn.sq (c + d * x)
    rw [L.fn.sec_eq]
    field_simp
    linear_combination -h2
  simp only [sub_eq_add_neg n 2, L.powDefined_sub_ofNat_iff, L.pow_sub_ofNat s0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .sec (c + d * x)) n = q at *
  generalize I.fn .sec (c + d * x) = σ at *
  generalize I.sin (c + d * x) = s at *
  have h3 : b ^ 2 * (σ ^ 2)⁻¹ = b ^ 2 - b ^ 2 * s ^ 2 := by
    field_simp
    linear_combination (-(b ^ 2)) * h1
  field_simp
  linear_combination (b ^ 2 * p * q) * h1

theorem rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_real : rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_complex : rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.conditions rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.body rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.result
      rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨-, -, h0, -⟩ := hc
  obtain ⟨⟨hm, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.csc_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  have h1 : I.fn .csc (c + d * x) ^ 2 * (1 - I.cos (c + d * x) ^ 2) = 1 := by
    have h2 := L.fn.sq (c + d * x)
    rw [L.fn.csc_eq]
    field_simp
    linear_combination -h2
  simp only [sub_eq_add_neg n 2, L.powDefined_sub_ofNat_iff, L.pow_sub_ofNat s0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .csc (c + d * x)) n = q at *
  generalize I.fn .csc (c + d * x) = σ at *
  generalize I.cos (c + d * x) = s at *
  have h3 : b ^ 2 * (σ ^ 2)⁻¹ = b ^ 2 - b ^ 2 * s ^ 2 := by
    field_simp
    linear_combination (-(b ^ 2)) * h1
  field_simp
  linear_combination (b ^ 2 * p * q) * h1

theorem rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_real : rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.HoldsForAllExponents .real :=
  rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_complex : rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.conditions rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.result
      rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have C0 := L.fn.sec_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  simp only [sub_eq_add_neg n 1, L.powDefined_sub_one_iff, L.pow_sub_one s0]
  rw [show (I.fn .sec (c + d * x))⁻¹ = I.cos (c + d * x) by rw [L.fn.sec_eq, inv_inv]]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .sec (c + d * x)) n = q at *
  generalize I.cos (c + d * x) = s at *
  have a0 : a ≠ 0 := by tauto
  field_simp
  ring

theorem rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_real : rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_complex : rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.conditions rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.result
      rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨⟨hm, hp⟩, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  simp only [sub_eq_add_neg n 1, L.powDefined_sub_one_iff, L.pow_sub_one s0]
  rw [show (I.fn .sec (c + d * x))⁻¹ = I.cos (c + d * x) by rw [L.fn.sec_eq, inv_inv]]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.sin (c + d * x)) p = v at *
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .sec (c + d * x)) n = q at *
  generalize I.cos (c + d * x) = s at *
  have a0 : a ≠ 0 := by tauto
  field_simp
  ring

theorem rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_real : rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_complex : rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.conditions rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.body rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.result
      rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have h1 : I.cos (2 * c + 2 * d * x) = 1 - 2 * I.sin (c + d * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (c + d * x)
  obtain ⟨-, -, -, ⟨n, rfl⟩, -⟩ := hc
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int] at hF ⊢
  have h3 : 2 * a + b - b * I.cos (2 * c + 2 * d * x) = 2 * (a + b * I.sin (c + d * x) ^ 2) := by
    rw [h1]
    linear_combination 0 * h2
  rw [h3, mul_zpow]
  have h4 := zpow_ne_zero n (two_ne_zero (α := 𝕜))
  refine ⟨⟨hF.1, mul_ne_zero two_ne_zero hF.2⟩, ⟨two_ne_zero, h4⟩, ?_⟩
  field_simp

theorem rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting_holds_real : rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.HoldsForAllExponents .real :=
  rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting_holds_complex : rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.conditions rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.body rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.result
      rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have h1 : I.cos (2 * c + 2 * d * x) = 1 - 2 * I.sin (c + d * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (c + d * x)
  obtain ⟨-, -, -, ⟨n, rfl⟩, -⟩ := hc
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int] at hF ⊢
  have h3 : 2 * a + b + b * I.cos (2 * c + 2 * d * x) = 2 * (a + b * I.cos (c + d * x) ^ 2) := by
    rw [h1]
    linear_combination (-2 * b) * h2
  rw [h3, mul_zpow]
  have h4 := zpow_ne_zero n (two_ne_zero (α := 𝕜))
  refine ⟨⟨hF.1, mul_ne_zero two_ne_zero hF.2⟩, ⟨two_ne_zero, h4⟩, ?_⟩
  field_simp

theorem rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting_holds_real : rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.HoldsForAllExponents .real :=
  rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting_holds_complex : rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.conditions rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.body rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.result
      rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "b" = b, env "c" = c at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  simp only [L.fn.sec_eq, L.fn.tan_eq] at hF ⊢
  have h3 : b + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) ^ 2 = (b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.cos (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.cos (d + e * x) = t at *
  field_simp

theorem rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting_holds_real : rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.HoldsForAllExponents .real :=
  rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting_holds_complex : rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.conditions rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.body rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.result
      rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "b" = b, env "a" = a, env "c" = c at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  simp only [L.fn.sec_eq, L.fn.tan_eq] at hF ⊢
  have h3 : b + a * (I.cos (d + e * x))⁻¹ ^ 2 + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) ^ 2 = (2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.cos (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.cos (d + e * x) = t at *
  field_simp

theorem rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting_holds_real : rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.HoldsForAllExponents .real :=
  rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting_holds_complex : rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.conditions rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.body rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.result
      rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "c" = c, env "b" = b at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.csc_ne _ hs
  simp only [L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  have h3 : c + b * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) ^ 2 = (b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.sin (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.sin (d + e * x) = t at *
  field_simp

theorem rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting_holds_real : rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.HoldsForAllExponents .real :=
  rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting_holds_complex : rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.conditions rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.body rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.result
      rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "c" = c, env "b" = b, env "a" = a at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.csc_ne _ hs
  simp only [L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  have h3 : c + b * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) ^ 2 + a * (I.sin (d + e * x))⁻¹ ^ 2 = (2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.sin (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.sin (d + e * x) = t at *
  field_simp

theorem rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting_holds_real : rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.HoldsForAllExponents .real :=
  rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting_holds_complex : rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
