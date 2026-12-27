module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules003To027AndUnreleasedRules026To028
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting.conditions rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting.body rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting.result rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (a + b * x)) (e := (k1 : 𝕜)) (r := I.sin (a + b * x) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (a + b * x)) (e := (k2 : 𝕜)) (r := I.cos (a + b * x) ^ k2) k2
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H4, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting.heads rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting.heads], fun E _ => rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting.heads rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting.heads], fun E _ => rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting.conditions rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting.body rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting.result rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k3 : 𝕜)) (r := (e + f * x) ^ k3) k3
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.sin (a + b * x)) (e := (k1 : 𝕜)) (r := I.sin (a + b * x) ^ k1) k1
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k2 : 𝕜)) (r := I.sin (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp1.1, hp2.1, hp3.1⟩, ?_⟩
  ring

theorem rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting.heads rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting.heads], fun E _ => rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting.heads rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting.heads], fun E _ => rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting.conditions rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting.body rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting.result rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k3 : 𝕜)) (r := (e + f * x) ^ k3) k3
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (a + b * x)) (e := (k1 : 𝕜)) (r := I.cos (a + b * x) ^ k1) k1
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (c + d * x)) (e := (k2 : 𝕜)) (r := I.cos (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp1.1, hp2.1, hp3.1⟩, ?_⟩
  ring

theorem rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting.heads rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting.heads], fun E _ => rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting.heads rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting.heads], fun E _ => rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting.conditions rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting.body rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting.result rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (a + b * x)) (e := (k1 : 𝕜)) (r := I.sin (a + b * x) ^ k1) k1
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (c + d * x)) (e := (k2 : 𝕜)) (r := I.cos (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H5, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting.heads rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting.heads], fun E _ => rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting.heads rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting.heads], fun E _ => rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts.heads rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts.heads rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts.heads rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts.heads rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts.heads rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts.heads rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts.heads rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts.heads rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts.heads rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts.heads rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts.heads rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts.heads rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

end

end OSR.Rubi
