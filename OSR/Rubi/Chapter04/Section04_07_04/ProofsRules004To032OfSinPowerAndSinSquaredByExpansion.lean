module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules001To017OfTwoPowersOfSinOrCos
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules018To033OfTwoPowersOfSinOrCos
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas.DoubleAnglePowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRule006CosPowerTimesSinPowerRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRule007TwoSinPowersRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRule033CosPowerTimesTwoSinPowersRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules001To005OfProductsOfSinAndCosPowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules008To010WithPowersOfSinInClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules011To012WithPowersOfSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules013To014WithPowersOfSinByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules015To016WithPowersOfSinByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules017To019WithPowersOfSinByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules020To022OfSinPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules023To025WithPowersOfSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules026To027OfSinPowerByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules030To032WithPowersOfSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules034To037OfCosPowerAndTwoSinPowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules038To039OfCosPowerAndTwoSinPowersByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules040To041OfCosPowerAndTwoSinPowersByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules042To043OfCosPowerAndTwoSinPowersByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules044To045OfCosPowerAndTwoSinPowersByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules046To049OfCosPowerAndTwoSinPowersByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules050To053OfCosPower -- shake: keep (proof discovery)

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.7.4: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.conditions rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.body rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.result
      rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "g" = g, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨h1, h2, -⟩ := hc
  have b0 : b ≠ 0 := by
    rintro rfl
    simp at h2
  obtain rfl : d = 2 * b := by
    field_simp at h2
    linear_combination h2.2
  obtain rfl : c = 2 * a := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1
  have h3 : I.cos (2 * a + 2 * b * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h4 := L.fn.sq (a + b * x)
  have h5 := L.fn.half
  refine ⟨by tauto, ?_⟩
  rw [h3]
  generalize P.pow (g * I.sin (2 * a + 2 * b * x)) p = u at *
  generalize I.sin (a + b * x) = s at *
  generalize I.cos (a + b * x) = t at *
  field_simp
  linear_combination (-4 * s ^ 2 * u) * h4

theorem rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion_holds_real : rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.HoldsForAllExponents .real :=
  rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion_holds_complex : rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.conditions rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.body rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.result
      rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "g" = g, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨h1, h2, -⟩ := hc
  have b0 : b ≠ 0 := by
    rintro rfl
    simp at h2
  obtain rfl : d = 2 * b := by
    field_simp at h2
    linear_combination h2.2
  obtain rfl : c = 2 * a := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1
  have h3 : I.cos (2 * a + 2 * b * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h4 := L.fn.sq (a + b * x)
  have h5 := L.fn.half
  refine ⟨by tauto, ?_⟩
  rw [h3]
  generalize P.pow (g * I.sin (2 * a + 2 * b * x)) p = u at *
  generalize I.sin (a + b * x) = s at *
  generalize I.cos (a + b * x) = t at *
  field_simp
  linear_combination (-2 * u) * h4

theorem rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion_holds_real : rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.HoldsForAllExponents .real :=
  rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion_holds_complex : rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.conditions rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.body rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.result
      rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "g" = g, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨h1, h2, -⟩ := hc
  have b0 : b ≠ 0 := by
    rintro rfl
    simp at h2
  obtain rfl : d = 2 * b := by
    field_simp at h2
    linear_combination h2.2
  obtain rfl : c = 2 * a := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1
  have h3 : I.cos (2 * a + 2 * b * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h4 := L.fn.sq (a + b * x)
  have h5 := L.fn.half
  refine ⟨by tauto, ?_⟩
  rw [h3]
  generalize P.pow (g * I.sin (2 * a + 2 * b * x)) p = u at *
  generalize I.sin (a + b * x) = s at *
  generalize I.cos (a + b * x) = t at *
  field_simp
  ring

theorem rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion_holds_real : rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.HoldsForAllExponents .real :=
  rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion_holds_complex : rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
