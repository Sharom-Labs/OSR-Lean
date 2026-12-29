module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules001To024
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules003To027AndUnreleasedRules026To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SharedIntegrals

@[expose] public section
set_option linter.unusedSimpArgs false

/-! # Removing selection tests from shared trigonometric integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integration by parts with the two subintegrals on their common domain. -/
def rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests : CalculusRule := { rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts with
  id := "integration.rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:26"
  conditions := [] }

def rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests.heads rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests.heads rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

/-- Integration by parts with the two subintegrals on their common domain. -/
def rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests : CalculusRule := { rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts with
  id := "integration.rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:27"
  conditions := [] }

def rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests.heads rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests.heads rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

/-- Integration by parts with the two subintegrals on their common domain. -/
def rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests : CalculusRule := { rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts with
  id := "integration.rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:28"
  conditions := [] }

def rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests.heads : List HeadSemantics := []

theorem rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests.heads rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests.heads rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByPartsWithoutSelectionTests.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

/-- The affine power is unchanged; its order need not be rational. -/
def rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder : CalculusRule := { rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting with
  id := "integration.rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:14"
  conditions := [.int (.var "n")] }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder.conditions rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder.body rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder.result
      rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder, rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨n, rfl⟩ := hc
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

theorem rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder_holds_complex : rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder_holds_of_laws InterpretationLaws.complex


/-- Over the reals the source domains also permit nonintegral trigonometric orders. -/
def rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder : CalculusRule := { rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting with
  id := "integration.rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:14"
  conditions := [] }

private theorem rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder_holds_real_aux :
    ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder.conditions rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder.body rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder.result
      rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder.integrals := by
  intro env hc
  by_cases hn : ∃ z : ℤ, env "n" = z
  · obtain ⟨z, hz⟩ := hn
    exact rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder_holds_of_laws InterpretationLaws.real env (by
      simp [rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyAffineOrder, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, hz])
  let L := InterpretationLaws.real
  have sub : ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
      [.nint (.var "n")] rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder.body rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder.result rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder.integrals := by
    refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
    simp only [rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder, rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
      one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
      pow_eq_zero_iff] at hF ⊢
    have hn : ¬ ∃ z : ℤ, env "n" = z := by
      simpa [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] using hc
    generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
    obtain ⟨⟨hm, hs, hsP⟩, ht, htP⟩ := hF
    have positive {v : ℝ} (h : PowerExtension.real.powDefined v n) : 0 < v :=
      h.elim id fun h => False.elim (hn h.2)
    have hcs := positive hsP
    have hsc := positive htP
    have S0 := L.fn.csc_ne _ hs
    have C0 := L.fn.sec_ne _ ht
    have h1 : FieldInterpretation.real.sin (2 * a + 2 * b * x) = 2 * FieldInterpretation.real.sin (a + b * x) * FieldInterpretation.real.cos (a + b * x) := by
      rw [← L.fn.sin_two]
      congr 1
      ring
    have h2 : FieldInterpretation.real.sin (2 * a + 2 * b * x) ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (mul_ne_zero two_ne_zero S0) C0
    have h3 : FieldInterpretation.real.fn .csc (a + b * x) * FieldInterpretation.real.fn .sec (a + b * x) = 2 * FieldInterpretation.real.fn .csc (2 * a + 2 * b * x) := by
      rw [L.fn.csc_eq, L.fn.sec_eq, L.fn.csc_eq, h1]
      field_simp
    have h4 : FieldInterpretation.real.fn .csc (2 * a + 2 * b * x) ≠ 0 := by
      rw [L.fn.csc_eq]
      exact inv_ne_zero h2
    have hpos : 0 < FieldInterpretation.real.fn .csc (2 * a + 2 * b * x) := by
      have h := mul_pos hcs hsc
      rw [h3] at h
      exact pos_of_mul_pos_right h (by norm_num)
    have h5 := congrArg (fun v : ℝ => v ^ n) h3
    rw [Real.mul_rpow hcs.le hsc.le, Real.mul_rpow (by norm_num) hpos.le] at h5
    refine ⟨⟨hm, L.fn.csc_of _ h2, .inl hpos⟩, .inl (by norm_num), ?_⟩
    change (2 : ℝ) ^ n * (_ * (_ ^ n)) = _ * (_ ^ n) * (_ ^ n)
    linear_combination -(PowerExtension.real.pow (c+d*x) m) * h5
  exact sub env (by
    simp [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, hn])

/-- The double-angle rewrite on the full real source domain. -/
theorem rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder_holds_real : rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder.HoldsForAllExponents .real :=
  rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewritingAtAnyRealOrder_holds_real_aux

end OSR.Rubi
