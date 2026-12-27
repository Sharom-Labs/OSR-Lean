module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy. -/
theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.conditions rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.body
        rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.result rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11, H12⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := q + 1) (r := P.pow (f + g * x) q *
      (f + g * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := q + 1 + -1) (r := P.pow (f + g * x) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : g * (q + 1) ≠ 0 := by
    rw [show g * (q + 1) = g * (q + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨hp1.1, (L.pow.ne_zero _ _ H11)⟩, ⟨⟨⟨⟨hp1.1, H11, H12⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H12 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H11)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f + g * x) q = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads],
      fun E _ => rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy. -/
theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.conditions
        rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.body rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.result
        rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy) rfl (by decide) fun
      env hc x hF => ?_
  simp only [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "q" = q, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := g * x) (e := q + 1) (r := P.pow (g * x) q * (g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * x) (e := q + 1 + -1) (r := P.pow (g * x) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : g * (q + 1) ≠ 0 := by
    rw [show g * (q + 1) = g * (q + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, (L.pow.ne_zero _ _ H14)⟩, ⟨hp1.1, H12, H13⟩, (L.pow.ne_zero _ _ H14)⟩, ⟨⟨⟨⟨⟨hn2,
      ⟨hp1.1, hn3⟩, hp1.1, H12, H13⟩, H14, H15⟩, mul_ne_zero (H2) (pow_ne_zero _ (hn3))⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H13 rfl, fun _ => FunctionHasDerivativeAt.ln lc H15 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H14)
  have hx2 : P.pow x m ≠ 0 := (L.pow_ne H12)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H14)
  generalize P.pow (g * x) q = X1 at *
  generalize P.pow x m = X2 at *
  generalize P.pow (d + e * x) n = X3 at *
  generalize I.ln (f * X2) = X4 at *
  generalize I.ln (c * X3) = X5 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads],
      fun E _ => rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction. -/
theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction.conditions
        rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction.body rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction.result
        rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction) rfl (by decide) fun
      env hc x hF => ?_
  simp only [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H8, H9⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨⟨H8, H9⟩, H10, H11⟩, mul_ne_zero (by norm_num)
      (H2)⟩, mul_ne_zero (by norm_num) (H2)⟩, fun _ => FunctionHasDerivativeAt.ln lc H9 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H11 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow x m ≠ 0 := (L.pow_ne H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (f * X1) = X3 at *
  generalize I.ln (c * X2) = X4 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction.heads rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction.heads],
      fun E _ => rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction.heads rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- integration.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy. -/
theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.conditions rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.body
        rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.result rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "n" = n, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H10, H13⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨⟨hp1.1, H10, H13⟩, H10, H13⟩, hn2⟩,
      hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads],
      fun E _ => rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
