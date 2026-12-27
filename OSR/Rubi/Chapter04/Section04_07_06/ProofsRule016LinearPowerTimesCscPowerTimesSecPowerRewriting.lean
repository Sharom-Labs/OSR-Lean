module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules001To024
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_06.Lemmas.PartsForIntegerPowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule001LinearPowerTimesSinPowerTimesCosReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule002LinearPowerTimesSinTimesCosPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule007LinearPowerTimesCscPowerTimesCotReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule008LinearPowerTimesSecSquaredTimesTanPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule009LinearPowerTimesCscSquaredTimesCotPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule019LinearPowerTimesCosTimesPowerOfLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRules004To006OfLinearPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRules010To011OfLinearPowerAndTanPowerByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_06.ProofsRules012To016OfLinearPower -- shake: keep (proof discovery)

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.7.6: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.conditions rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.body rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.result
      rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨n, rfl⟩, -⟩ := hc
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int] at hF ⊢
  obtain ⟨⟨hm, hs, hs0⟩, ht, ht0⟩ := hF
  have S0 := L.fn.csc_ne _ hs
  have C0 := L.fn.sec_ne _ ht
  have h1 : I.sin (2 * a + 2 * b * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) := by
    rw [← L.fn.sin_two]
    congr 1
    ring
  have h2 : I.sin (2 * a + 2 * b * x) ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero S0) C0
  have h3 : I.fn .csc (a + b * x) * I.fn .sec (a + b * x) = 2 * I.fn .csc (2 * a + 2 * b * x) := by
    rw [L.fn.csc_eq, L.fn.sec_eq, L.fn.csc_eq, h1]
    field_simp
  have h4 : I.fn .csc (2 * a + 2 * b * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero h2
  have h5 := congrArg (· ^ n) h3
  simp only [mul_zpow] at h5
  refine ⟨⟨hm, L.fn.csc_of _ h2, h4⟩, two_ne_zero, ?_⟩
  linear_combination (-(P.pow (c + d * x) m)) * h5

theorem rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting_holds_complex : rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
