module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules003To027AndUnreleasedRules026To028
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting.conditions rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting.body rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting.result rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (a + b * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (a + b
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H4, ⟨L.sinh_defined _, hp1.1⟩, L.cosh_defined _, hp2.1⟩, ?_⟩
  ring

theorem rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting.heads rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting.heads], fun E _ => rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting.heads rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting.heads], fun E _ => rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting.conditions rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting.body rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting.result rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k3 : 𝕜)) (r := (e + f
      * x) ^ k3) k3 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (c + d * x)) (e := (k2 : 𝕜)) (r := I.fn .sinh (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨L.sinh_defined _, hp2.1⟩, L.sinh_defined _, hp3.1⟩, ?_⟩
  ring

theorem rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting.heads rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting.heads], fun E _ => rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting.heads rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting.heads], fun E _ => rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting.conditions rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting.body rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting.result rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k3 : 𝕜)) (r := (e + f
      * x) ^ k3) k3 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .cosh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (c + d * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨L.cosh_defined _, hp2.1⟩, L.cosh_defined _, hp3.1⟩, ?_⟩
  ring

theorem rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting.heads rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting.heads], fun E _ => rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting.heads rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting.heads], fun E _ => rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting.conditions rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting.body rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting.result rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (c + d * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H5, ⟨L.sinh_defined _, hp1.1⟩, L.cosh_defined _, hp2.1⟩, ?_⟩
  ring

theorem rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting.heads rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting.heads], fun E _ => rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting.heads rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting.heads], fun E _ => rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts.heads rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts.heads rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts.heads rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts.heads rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts.heads rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts.heads rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).2⟩

theorem rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts.heads rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts.heads rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts.heads rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts.heads rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts.heads rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

theorem rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts.heads rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_c_add_d_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "d" (by decide) env Φ v).1⟩

end

end OSR.Rubi
