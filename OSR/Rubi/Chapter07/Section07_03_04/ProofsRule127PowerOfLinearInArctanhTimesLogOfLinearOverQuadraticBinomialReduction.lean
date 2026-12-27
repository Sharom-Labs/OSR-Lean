module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules109To127WithPowersOfQuadraticBinomial
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (lc : LogDerivativeLaws I)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.conditions rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.body rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.result rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.integrals :=
        by
  refine L.reduction_holds (derivative% rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "f" = f, env "g" = g,
      env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hz1 : (a + I.fn .arctanh (variableC * x) * b) ^ (k1 + 1) = (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, hz1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arctanh (variableC * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : b * variableC * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * variableC * d * ((k1 : 𝕜) + 1) = b * variableC * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H5)) (hn2)
  refine ⟨⟨⟨H7, hp2.1⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨⟨H7, hp2.1⟩, H9⟩, hn3⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl, fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : f + g * x ≠ 0 := (lc.ln_ne _ H9)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.ln (f + g * x) = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  generalize eD4 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.conditions
        rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.body rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.result
        rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "f" = f, env "g" = g,
      env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hz1 : (a + I.fn .arctanh (variableC * x) * b) ^ (k1 + 1) = (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, hz1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arctanh (variableC * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : b * variableC * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * variableC * d * ((k1 : 𝕜) + 1) = b * variableC * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H5)) (hn2)
  refine ⟨⟨⟨H7, hp2.1⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨⟨H7, hp2.1⟩, H9⟩, hn3⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl, fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : f + g * x ≠ 0 := (lc.ln_ne _ H9)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.ln (f + g * x) = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  generalize eD4 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads], fun E _ =>
    rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E)
        (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.conditions rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.body
        rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.result rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "f" = f, env "g" = g,
      env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hz1 : (a + I.fn .arctanh (variableC * x) * b) ^ (k1 + 1) = (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, hz1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arctanh (variableC * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : b * variableC * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * variableC * d * ((k1 : 𝕜) + 1) = b * variableC * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H5)) (hn2)
  refine ⟨⟨⟨H7, hp2.1⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨⟨H7, hp2.1⟩, H9⟩, hn3⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl, fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : f + g * x ≠ 0 := (lc.ln_ne _ H9)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.ln (f + g * x) = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  generalize eD4 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads], fun E _ =>
    rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

end

end OSR.Rubi
