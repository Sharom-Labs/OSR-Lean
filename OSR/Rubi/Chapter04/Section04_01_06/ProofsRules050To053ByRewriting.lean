module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule028LinearInSinOverLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule031LinearInSinTimesPowerOfLinearInCosAndSinClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule032LinearInCosTimesPowerOfLinearInCosAndSinClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule034LinearInSinTimesPowerOfLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule035LinearInCosTimesPowerOfLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule037LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule038LinearInSinTimesPowerOfLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule039LinearInCosTimesPowerOfLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule040LinearInCosAndSinOverSqrtOfLinearInCosAndSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule048LinearInSinTimesPowerOfLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRule049LinearInCosTimesPowerOfLinearInCosAndSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRules029To030OfLinearInCosAndSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRules041To046OfSquareOfLinearInCosAndSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRules050To052WithPowersOfCosOrTanOrCotAndLinearInSecOrCscByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRules053To059ByRewriting -- shake: keep (proof discovery)

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.6: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting.conditions rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting.body rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting.result
      rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "c" = c at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have C0 := L.fn.tan_ne _ h2
  simp only [L.fn.sec_eq, L.fn.tan_eq] at h3 ⊢
  have h4 : a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
      (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) * (I.cos (d + e * x))⁻¹ := by
    field_simp
    ring
  rw [h4] at h3 ⊢
  have h5 := left_ne_zero_of_mul h3
  exact ⟨h5, by field_simp⟩

theorem rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting_holds_real : rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting.HoldsForAllExponents .real :=
  rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting_holds_complex : rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting.conditions rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting.body rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting.result
      rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "c" = c at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have C0 := L.fn.cot_ne _ h2
  simp only [L.fn.csc_eq, L.fn.cot_eq] at h3 ⊢
  have h4 : a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
      (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) * (I.sin (d + e * x))⁻¹ := by
    field_simp
    ring
  rw [h4] at h3 ⊢
  have h5 := left_ne_zero_of_mul h3
  exact ⟨h5, by field_simp⟩

theorem rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting_holds_real : rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting.HoldsForAllExponents .real :=
  rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting_holds_complex : rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting.conditions rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting.body rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting.result
      rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨k, rfl⟩ := hc
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int] at hF ⊢
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hF
  have C0 := L.fn.tan_ne _ h2
  simp only [L.fn.sec_eq, L.fn.tan_eq] at h3 ⊢
  have h4 : a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
      (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) * (I.cos (d + e * x))⁻¹ := by
    field_simp
    ring
  rw [h4] at h3 ⊢
  rw [mul_zpow, inv_zpow]
  have h6 := zpow_ne_zero k C0
  exact ⟨left_ne_zero_of_mul h3, by field_simp⟩

theorem rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting_holds_real : rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting.HoldsForAllExponents .real :=
  rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting_holds_complex : rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting.conditions rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting.body rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting.result
      rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨k, rfl⟩ := hc
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int] at hF ⊢
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hF
  have C0 := L.fn.cot_ne _ h2
  simp only [L.fn.csc_eq, L.fn.cot_eq] at h3 ⊢
  have h4 : a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
      (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) * (I.sin (d + e * x))⁻¹ := by
    field_simp
    ring
  rw [h4] at h3 ⊢
  rw [mul_zpow, inv_zpow]
  have h6 := zpow_ne_zero k C0
  exact ⟨left_ne_zero_of_mul h3, by field_simp⟩

theorem rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting_holds_real : rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting.HoldsForAllExponents .real :=
  rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting_holds_complex : rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
