module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerWeight
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules013To050BySubstitution
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LinearCombinationFunctions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: constants taken out, and the integrand in terms of powers, over ℝ and over ℂ off the cuts -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting_holds_of_laws (L : InterpretationLaws I P) (X : LogarithmPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting.conditions rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting.body rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting.result rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hF
  have p1 := Section06_07_08.pow_eq_exp_mul_ln X b h2
  have h4 : P.pow (c * P.pow x n) b * 2⁻¹ + -1 * 1 * (2 * P.pow (c * P.pow x n) b)⁻¹ =
      I.fn .sinh (b * I.ln (c * P.pow x n)) := by
    rw [p1.2, L.fn.sinh_exp, mul_inv]; ring
  rw [h4]
  exact ⟨⟨⟨⟨h1, p1.1⟩, ⟨h1, p1.1⟩, mul_ne_zero two_ne_zero (L.pow_ne p1.1)⟩, h3⟩, rfl⟩

theorem rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting.heads rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting.heads], fun E _ => rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E)⟩

theorem rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting.heads rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting])
      (by simp [rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (Section06_07_08.logarithmPower_complexAwayFromLogCut E)

theorem rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting_holds_of_laws (L : InterpretationLaws I P) (X : LogarithmPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting.conditions rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting.body rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting.result rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hF
  have p1 := Section06_07_08.pow_eq_exp_mul_ln X b h2
  have h4 : P.pow (c * P.pow x n) b * 2⁻¹ + 1 * (2 * P.pow (c * P.pow x n) b)⁻¹ =
      I.fn .cosh (b * I.ln (c * P.pow x n)) := by
    rw [p1.2, L.fn.cosh_exp, mul_inv]; ring
  rw [h4]
  exact ⟨⟨⟨⟨h1, p1.1⟩, ⟨h1, p1.1⟩, mul_ne_zero two_ne_zero (L.pow_ne p1.1)⟩, h3⟩, rfl⟩

theorem rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting.heads rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting.heads], fun E _ => rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E)⟩

theorem rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting.heads rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting])
      (by simp [rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (Section06_07_08.logarithmPower_complexAwayFromLogCut E)

theorem rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting_holds_of_laws (L : InterpretationLaws I P) (X : LogarithmPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting.conditions rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting.body rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting.result rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hq⟩ := hc
  have hd : d ≠ 0 := by rintro rfl; norm_num at hq
  have hb : b ≠ 0 := by rintro rfl; norm_num at hq
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hk0 : (k : 𝕜) ≠ 0 := fun h => by rw [h] at hq; norm_num at hq
  have hw := L.pow.ne_zero _ _ h2
  have p1 := Section06_07_08.pow_eq_exp_mul_ln X (-1 * (k : 𝕜)⁻¹) h1
  have p2 := Section06_07_08.pow_eq_exp_mul_ln X (1 * (k : 𝕜)⁻¹) h1
  have h3 : -1 * I.exp (-1 * a * b * d ^ 2 * k) * P.pow x (-1 * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k) * P.pow x (1 * (k : 𝕜)⁻¹) =
        2 * b * d * k * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, mul_assoc, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.sinh_exp]
    have h4 : (b * d * k - 1) * (b * d * k + 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : (k : 𝕜)⁻¹ = b * d := by field_simp; linear_combination -h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h5
    · have h6 : (k : 𝕜)⁻¹ = -(b * d) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h5
  have h0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) hb) hd) hk0
  have q1 := L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hb rfl rfl
  have q3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hd rfl rfl
  have q4 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hk0 rfl rfl
  have q5 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero h0 hw) rfl rfl
  have q6 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, ← mul_zpow, ← mul_zpow, ← mul_zpow]
  refine ⟨⟨⟨⟨hk0, p1.1⟩, hk0, p2.1⟩, q5.1⟩, ⟨⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, zpow_ne_zero k h0⟩, ?_⟩
  rw [mul_zpow _ (I.fn .sinh _), one_mul, inv_mul_cancel_left₀ (zpow_ne_zero k h0)]

theorem rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting.heads rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E)⟩

theorem rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting.heads rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (Section06_07_08.logarithmPower_complexAwayFromLogCut E)

theorem rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting_holds_of_laws (L : InterpretationLaws I P) (X : LogarithmPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting.conditions rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting.body rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting.result rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hq⟩ := hc
  have hd : d ≠ 0 := by rintro rfl; norm_num at hq
  have hb : b ≠ 0 := by rintro rfl; norm_num at hq
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hk0 : (k : 𝕜) ≠ 0 := fun h => by rw [h] at hq; norm_num at hq
  have hw := L.pow.ne_zero _ _ h2
  have p1 := Section06_07_08.pow_eq_exp_mul_ln X (-1 * (k : 𝕜)⁻¹) h1
  have p2 := Section06_07_08.pow_eq_exp_mul_ln X (1 * (k : 𝕜)⁻¹) h1
  have h3 : I.exp (-1 * a * b * d ^ 2 * k) * P.pow x (-1 * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k) * P.pow x (1 * (k : 𝕜)⁻¹) =
        2 * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.cosh_exp]
    have h4 : (b * d * k - 1) * (b * d * k + 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : (k : 𝕜)⁻¹ = b * d := by field_simp; linear_combination -h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      ring
    · have h6 : (k : 𝕜)⁻¹ = -(b * d) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      ring
  have q1 := L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q5 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) hw) rfl rfl
  have q6 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hw rfl rfl
  have h7 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [h3, q1.2, q5.2, q6.2]
  refine ⟨⟨⟨⟨hk0, p1.1⟩, hk0, p2.1⟩, q5.1⟩, ⟨q1.1, h7⟩, ?_⟩
  rw [mul_zpow, one_mul, inv_mul_cancel_left₀ h7]

theorem rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting.heads rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E)⟩

theorem rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting.heads rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (Section06_07_08.logarithmPower_complexAwayFromLogCut E)

theorem rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting_holds_of_laws (L : InterpretationLaws I P) (X : LogarithmPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting.conditions rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting.body rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting.result rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hq, hm1⟩ := hc
  have hm : m + 1 ≠ 0 := fun h => hm1 (by linear_combination h)
  have hm2 : (m + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hd : d ≠ 0 := by rintro rfl; exact hm2 (by linear_combination -hq)
  have hb : b ≠ 0 := by rintro rfl; exact hm2 (by linear_combination -hq)
  obtain ⟨h00, ⟨h1, -⟩, h2⟩ := hF
  have hk0 : (k : 𝕜) ≠ 0 := fun h => hm2 (by rw [h] at hq; linear_combination -hq)
  have hw := L.pow.ne_zero _ _ h2
  have p1 := Section06_07_08.pow_eq_exp_mul_ln X (-1 * (m + 1) * (k : 𝕜)⁻¹) h1
  have p2 := Section06_07_08.pow_eq_exp_mul_ln X ((m + 1) * (k : 𝕜)⁻¹) h1
  have h3 : -1 * I.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x (-1 * (m + 1) * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x ((m + 1) * (k : 𝕜)⁻¹) =
        2 * b * d * k * (m + 1)⁻¹ * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, mul_assoc, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.sinh_exp]
    have h4 : (b * d * k - (m + 1)) * (b * d * k + (m + 1)) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : b = (m + 1) * (k : 𝕜)⁻¹ * d⁻¹ := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d
          * (a + b * I.ln x)) by
          rw [h6]; field_simp; ring,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; field_simp, L.fn.exp_neg]
      have h7 : b * d * k * (m + 1)⁻¹ = 1 := by field_simp; linear_combination h5
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h7
    · have h6 : b = -((m + 1) * (k : 𝕜)⁻¹ * d⁻¹) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d
          * (a + b * I.ln x) by
          rw [h6]; field_simp,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b
            * I.ln x)) by
          rw [h6]; field_simp; ring, L.fn.exp_neg]
      have h7 : b * d * k * (m + 1)⁻¹ = -1 := by field_simp; linear_combination h5
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h7
  have h0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) hb) hd) hk0
  have q1 := L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hb rfl rfl
  have q3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hd rfl rfl
  have q4 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hk0 rfl rfl
  have h8 : 2 * b * d * k * (m + 1)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hm)
  have q5 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero h8 hw) rfl rfl
  have q6 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hw rfl rfl
  have q7 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hm rfl rfl
  rw [h3, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, ← mul_zpow, ← mul_zpow, ← mul_zpow]
  refine ⟨⟨h00, ⟨⟨hm, hk0, p1.1⟩, hm, hk0, p2.1⟩, q5.1⟩,
    ⟨q7.1, ⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, zpow_ne_zero k h0⟩, ?_⟩
  have h9 : (m + 1) ^ k ≠ 0 := zpow_ne_zero k hm
  have h10 : (2 * b * d * k) ^ k ≠ 0 := zpow_ne_zero k h0
  rw [mul_zpow _ (I.fn .sinh _), mul_zpow _ (m + 1)⁻¹, inv_zpow]
  field_simp

theorem rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting.heads rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E)⟩

theorem rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting.heads rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (Section06_07_08.logarithmPower_complexAwayFromLogCut E)

theorem rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting_holds_of_laws (L : InterpretationLaws I P) (X : LogarithmPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting.conditions rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting.body rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting.result rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hq, hm1⟩ := hc
  have hm : m + 1 ≠ 0 := fun h => hm1 (by linear_combination h)
  have hm2 : (m + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hd : d ≠ 0 := by rintro rfl; exact hm2 (by linear_combination -hq)
  have hb : b ≠ 0 := by rintro rfl; exact hm2 (by linear_combination -hq)
  obtain ⟨h00, ⟨h1, -⟩, h2⟩ := hF
  have hk0 : (k : 𝕜) ≠ 0 := fun h => hm2 (by rw [h] at hq; linear_combination -hq)
  have hw := L.pow.ne_zero _ _ h2
  have p1 := Section06_07_08.pow_eq_exp_mul_ln X (-1 * (m + 1) * (k : 𝕜)⁻¹) h1
  have p2 := Section06_07_08.pow_eq_exp_mul_ln X ((m + 1) * (k : 𝕜)⁻¹) h1
  have h3 : I.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x (-1 * (m + 1) * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x ((m + 1) * (k : 𝕜)⁻¹) =
        2 * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.cosh_exp]
    have h4 : (b * d * k - (m + 1)) * (b * d * k + (m + 1)) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : b = (m + 1) * (k : 𝕜)⁻¹ * d⁻¹ := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d
          * (a + b * I.ln x)) by
          rw [h6]; field_simp; ring,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; field_simp, L.fn.exp_neg]
      ring
    · have h6 : b = -((m + 1) * (k : 𝕜)⁻¹ * d⁻¹) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d
          * (a + b * I.ln x) by
          rw [h6]; field_simp,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b
            * I.ln x)) by
          rw [h6]; field_simp; ring, L.fn.exp_neg]
      ring
  have q1 := L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q5 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) hw) rfl rfl
  have q6 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hw rfl rfl
  have h7 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [h3, q1.2, q5.2, q6.2]
  refine ⟨⟨h00, ⟨⟨hm, hk0, p1.1⟩, hm, hk0, p2.1⟩, q5.1⟩, ⟨q1.1, h7⟩, ?_⟩
  rw [mul_zpow]
  field_simp

theorem rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting.heads rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E)⟩

theorem rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting.heads rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (Section06_07_08.logarithmPower_complexAwayFromLogCut E)

theorem rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting_holds_of_laws (L : InterpretationLaws I P) (X : LogarithmPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting.conditions rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting.body rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting.result rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.sech_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := Section06_07_08.pow_eq_exp_mul_ln X (-1 * b * d * k) h1
  have p2 := Section06_07_08.pow_eq_exp_mul_ln X (-2 * b * d) h1
  have h3 : 1 + I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p2.2, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.cosh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨p1.1, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .cosh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination e1

theorem rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting.heads rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E)⟩

theorem rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting.heads rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (Section06_07_08.logarithmPower_complexAwayFromLogCut E)

theorem rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting_holds_of_laws (L : InterpretationLaws I P) (X : LogarithmPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting.conditions rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting.body rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting.result rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.csch_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := Section06_07_08.pow_eq_exp_mul_ln X (-1 * b * d * k) h1
  have p2 := Section06_07_08.pow_eq_exp_mul_ln X (-2 * b * d) h1
  have h3 : 1 + -1 * I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p2.2, mul_assoc, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.sinh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
    ring
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨p1.1, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .sinh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination e1

theorem rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting.heads rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E)⟩

theorem rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting.heads rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (Section06_07_08.logarithmPower_complexAwayFromLogCut E)

theorem rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting_holds_of_laws (L : InterpretationLaws I P) (X : LogarithmPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting.conditions rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting.body rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting.result rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨h0, ⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.sech_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := Section06_07_08.pow_eq_exp_mul_ln X (-1 * b * d * k) h1
  have p2 := Section06_07_08.pow_eq_exp_mul_ln X (-2 * b * d) h1
  have h3 : 1 + I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p2.2, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.cosh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨⟨h0, p1.1⟩, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .cosh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination P.pow (e * x) m * e1

theorem rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting.heads rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E)⟩

theorem rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting.heads rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (Section06_07_08.logarithmPower_complexAwayFromLogCut E)

theorem rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting_holds_of_laws (L : InterpretationLaws I P) (X : LogarithmPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting.conditions rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting.body rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting.result rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨h0, ⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.csch_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := Section06_07_08.pow_eq_exp_mul_ln X (-1 * b * d * k) h1
  have p2 := Section06_07_08.pow_eq_exp_mul_ln X (-2 * b * d) h1
  have h3 : 1 + -1 * I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p2.2, mul_assoc, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.sinh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
    ring
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨⟨h0, p1.1⟩, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .sinh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination P.pow (e * x) m * e1

theorem rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting.heads rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E)⟩

theorem rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting.heads rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (Section06_07_08.logarithmPower_complexAwayFromLogCut E)

end

end OSR.Rubi
