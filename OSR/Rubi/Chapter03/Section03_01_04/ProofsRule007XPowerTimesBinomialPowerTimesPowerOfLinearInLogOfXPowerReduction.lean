module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = x ^ n`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.conditions rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.body rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.result rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd1 := S.scale (f) (x) _ Ho1 H3 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (rfl)
  have hp5 := L.shift (v := d + e * P.pow x r) (e := q + 1) (r := P.pow (d + e * P.pow x r) q
      * (d + e * P.pow x r)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d + e * P.pow x r) (e := q + 1 + -1) (r := P.pow (d + e
      * P.pow x r) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k1 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k1
      * (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H17) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1 * 1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : e * r * (q + 1) ≠ 0 := by
    rw [show e * r * (q + 1) = e * r * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨⟨H13, hp5.1⟩, ⟨H15, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨hsc1.1, H13, hp5.1⟩,
      ⟨H15, H16⟩, hp4.1⟩, hn2⟩, hsc1.1, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (d + e * P.pow x r) q * (a + b * I.ln (c
      * P.pow x n)) ^ k1)) ((L.alg.mul_base _ _ _ Ho1 H12 hp1.1).2.trans (by rw [hp1.2])) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (r + -1 * 1) = X3 at *
  generalize P.pow f (r + -1 * 1) = X4 at *
  generalize I.ln (c * X2) = X5 at *
  generalize P.pow (d + e * X1) q = X6 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X7 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.conditions
        rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.body rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.result
        rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd1 := S.scale (f) (x) _ Ho1 H3 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (rfl)
  have hp5 := L.shift (v := d + e * P.pow x r) (e := q + 1) (r := P.pow (d + e * P.pow x r) q
      * (d + e * P.pow x r)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d + e * P.pow x r) (e := q + 1 + -1) (r := P.pow (d + e
      * P.pow x r) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k1 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k1
      * (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H17) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1 * 1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : e * r * (q + 1) ≠ 0 := by
    rw [show e * r * (q + 1) = e * r * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨⟨H13, hp5.1⟩, ⟨H15, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨hsc1.1, H13, hp5.1⟩,
      ⟨H15, H16⟩, hp4.1⟩, hn2⟩, hsc1.1, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (d + e * P.pow x r) q * (a + b * I.ln (c
      * P.pow x n)) ^ k1)) ((L.alg.mul_base _ _ _ Ho1 H12 hp1.1).2.trans (by rw [hp1.2])) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (r + -1 * 1) = X3 at *
  generalize P.pow f (r + -1 * 1) = X4 at *
  generalize I.ln (c * X2) = X5 at *
  generalize P.pow (d + e * X1) q = X6 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X7 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.heads], fun E _ =>
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E)
        (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.conditions rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.body
        rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.result rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd1 := S.scale (f) (x) _ Ho1 H3 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (rfl)
  have hp5 := L.shift (v := d + e * P.pow x r) (e := q + 1) (r := P.pow (d + e * P.pow x r) q
      * (d + e * P.pow x r)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d + e * P.pow x r) (e := q + 1 + -1) (r := P.pow (d + e
      * P.pow x r) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k1 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k1
      * (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H17) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1 * 1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : e * r * (q + 1) ≠ 0 := by
    rw [show e * r * (q + 1) = e * r * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨⟨H13, hp5.1⟩, ⟨H15, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨hsc1.1, H13, hp5.1⟩,
      ⟨H15, H16⟩, hp4.1⟩, hn2⟩, hsc1.1, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (d + e * P.pow x r) q * (a + b * I.ln (c
      * P.pow x n)) ^ k1)) ((L.alg.mul_base _ _ _ Ho1 H12 hp1.1).2.trans (by rw [hp1.2])) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (r + -1 * 1) = X3 at *
  generalize P.pow f (r + -1 * 1) = X4 at *
  generalize I.ln (c * X2) = X5 at *
  generalize P.pow (d + e * X1) q = X6 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X7 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads], fun E _ =>
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.conditions
        rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.body rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.result
        rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd1 := S.scale (f) (x) _ Ho1 H3 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (rfl)
  have hp5 := L.shift (v := d + e * P.pow x r) (e := q + 1) (r := P.pow (d + e * P.pow x r) q
      * (d + e * P.pow x r)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d + e * P.pow x r) (e := q + 1 + -1) (r := P.pow (d + e
      * P.pow x r) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k1 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k1
      * (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H17) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1 * 1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : e * r * (q + 1) ≠ 0 := by
    rw [show e * r * (q + 1) = e * r * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨⟨H13, hp5.1⟩, ⟨H15, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨hsc1.1, H13, hp5.1⟩,
      ⟨H15, H16⟩, hp4.1⟩, hn2⟩, hsc1.1, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (d + e * P.pow x r) q * (a + b * I.ln (c
      * P.pow x n)) ^ k1)) ((L.alg.mul_base _ _ _ Ho1 H12 hp1.1).2.trans (by rw [hp1.2])) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (r + -1 * 1) = X3 at *
  generalize P.pow f (r + -1 * 1) = X4 at *
  generalize I.ln (c * X2) = X5 at *
  generalize P.pow (d + e * X1) q = X6 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X7 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.heads], fun E _ =>
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
