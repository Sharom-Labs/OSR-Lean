module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules012To016OfPowerOfLinearInCosAndSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_05.Lemmas.Provenance -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.Lemmas.ThreeIntegralExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule029SinPowerOverLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule030CosPowerOverLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule031OneOverProductOfSinAndLinearInCosAndSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule032OneOverProductOfCosAndLinearInCosAndSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule033SinPowerOverLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule034CosPowerOverLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule035PowerOfLinearInCosAndSinOverSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule036PowerOfLinearInCosAndSinOverCosReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule037SinPowerTimesPowerOfLinearInCosAndSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule038CosPowerTimesPowerOfLinearInCosAndSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules004To006OfPowersOfSinAndCos -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules007To020OfPowersOfCosAndLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules021To026WithPowersOfSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules027To028OfLinearInCosAndSinByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules039To040OfPowersOfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules047To095OfPowersOfLinearInSinAndCosOrSinOfBinomial -- shake: keep (proof discovery)

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.5: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.conditions rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.body rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.result
      rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate, rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hm, ⟨k, rfl⟩, -⟩ := hc
  obtain rfl : m = -(k : 𝕜) := by linear_combination hm
  simp only [L.pow_int_defined_iff_ne_zero, L.powDefined_neg_int_iff_ne_zero, L.pow_int, L.pow_neg_int] at *
  obtain ⟨hc0, hu⟩ := hF
  have h1 : a + b * I.tan (c + d * x) = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (I.cos (c + d * x))⁻¹ := by
    rw [L.fn.tan_eq]
    field_simp
  rw [h1, mul_zpow, inv_zpow]
  exact ⟨⟨L.fn.tan_of _ hc0, mul_ne_zero hu (inv_ne_zero hc0)⟩, mul_comm _ _⟩

theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate_holds_real : rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate_holds_complex : rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting.conditions rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting.body rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting.result
      rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨h0, ⟨k, rfl⟩, -, -, -, a0, b0⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have h1 : (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) = a * b := by
    linear_combination I.sin (c + d * x) * I.cos (c + d * x) * h0 + a * b * L.fn.sq (c + d * x)
  have h2 := mul_ne_zero a0 b0
  rw [← h1] at h2
  have hv := right_ne_zero_of_mul h2
  have hu := left_ne_zero_of_mul h2
  simp only [L.pow_int_defined_iff_ne_zero, L.powDefined_neg_int_iff_ne_zero, L.pow_int, L.pow_neg_int, ← mul_zpow] at *
  have h3 : (a * b) ^ k = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k := by rw [← h1, mul_zpow]
  refine ⟨⟨hs, hv⟩, ⟨a0, b0⟩, ?_⟩
  rw [h3]
  have h4 := zpow_ne_zero k hv
  generalize (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k = V at *
  generalize (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k = U at *
  field_simp

theorem rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_complex : rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting.conditions rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting.body rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting.result
      rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨h0, ⟨k, rfl⟩, -, -, -, a0, b0⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have h1 : (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) = a * b := by
    linear_combination I.sin (c + d * x) * I.cos (c + d * x) * h0 + a * b * L.fn.sq (c + d * x)
  have h2 := mul_ne_zero a0 b0
  rw [← h1] at h2
  have hv := right_ne_zero_of_mul h2
  have hu := left_ne_zero_of_mul h2
  simp only [L.pow_int_defined_iff_ne_zero, L.powDefined_neg_int_iff_ne_zero, L.pow_int, L.pow_neg_int, ← mul_zpow] at *
  have h3 : (a * b) ^ k = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k := by rw [← h1, mul_zpow]
  refine ⟨⟨hs, hv⟩, ⟨a0, b0⟩, ?_⟩
  rw [h3]
  have h4 := zpow_ne_zero k hv
  generalize (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k = V at *
  generalize (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k = U at *
  field_simp

theorem rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting_holds_complex : rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting.conditions rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting.body rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting.result
      rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨h0, ⟨k, rfl⟩, -, -, -, -, a0, b0⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have h1 : (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) = a * b := by
    linear_combination I.sin (c + d * x) * I.cos (c + d * x) * h0 + a * b * L.fn.sq (c + d * x)
  have h2 := mul_ne_zero a0 b0
  rw [← h1] at h2
  have hv := right_ne_zero_of_mul h2
  have hu := left_ne_zero_of_mul h2
  simp only [L.pow_int_defined_iff_ne_zero, L.powDefined_neg_int_iff_ne_zero, L.pow_int, L.pow_neg_int, ← mul_zpow] at *
  have h3 : (a * b) ^ k = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k := by rw [← h1, mul_zpow]
  refine ⟨⟨hs, hv⟩, ⟨a0, b0⟩, ?_⟩
  rw [h3]
  have h4 := zpow_ne_zero k hv
  generalize (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k = V at *
  generalize (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k = U at *
  field_simp

theorem rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_complex : rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion.conditions rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion.body rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion.result
      rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨hC, hS⟩, hu⟩ := hF
  have C0 := L.pow.ne_zero _ _ hC
  have S0 := L.pow.ne_zero _ _ hS
  have h1 := L.fn.sq (c + d * x)
  simp only [sub_eq_add_neg, L.powDefined_sub_one_iff, L.pow_sub_one C0, L.pow_sub_one S0]
  refine ⟨by tauto, by tauto, ?_⟩
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  generalize P.pow (I.cos (c + d * x)) m = p at *
  generalize P.pow (I.sin (c + d * x)) n = q at *
  generalize I.sin (c + d * x) = s at *
  generalize I.cos (c + d * x) = t at *
  field_simp
  linear_combination (p * q * a * b) * h1

theorem rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion_holds_real : rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion_holds_complex : rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion.conditions rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion.body rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion.result
      rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨hC, hS⟩, hu⟩ := hF
  have C0 := L.pow.ne_zero _ _ hC
  have S0 := L.pow.ne_zero _ _ hS
  have u0 := L.pow.ne_zero _ _ hu
  have h1 := L.fn.sq (c + d * x)
  simp only [sub_eq_add_neg, L.powDefined_sub_one_iff, L.pow_sub_one C0, L.pow_sub_one S0, L.powDefined_add_one_iff,
    L.pow_add_one u0]
  refine ⟨by tauto, by tauto, ?_⟩
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  generalize P.pow (I.cos (c + d * x)) m = p' at *
  generalize P.pow (I.sin (c + d * x)) n = q at *
  generalize P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) p = r at *
  generalize I.sin (c + d * x) = s at *
  generalize I.cos (c + d * x) = t at *
  field_simp
  linear_combination (p' * q * r * a * b) * h1

theorem rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion_holds_real : rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion_holds_complex : rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
