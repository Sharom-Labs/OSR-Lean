module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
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

/-- integration.rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction. -/
theorem rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction.conditions
        rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction.body rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction.result
        rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction) rfl (by decide) fun
      env hc x hF => ?_
  simp only [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "q" = q, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨⟨⟨H11, H12⟩, H13⟩, ⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hp4 := L.shift (v := I.ln (f * P.pow x q)) (e := m + 1) (r := P.pow (I.ln
      (f * P.pow x q)) m * I.ln (f * P.pow x q)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := I.ln (f * P.pow x q)) (e := m + 1 + -1) (r := P.pow (I.ln
      (f * P.pow x q)) m) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p *
      (d + e * P.pow x n)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : q * (m + 1) ≠ 0 := by
    rw [show q * (m + 1) = q * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨hp3.1, ⟨H11, H12⟩, hp4.1⟩, H14, (L.pow.ne_zero _ _ H15)⟩, ⟨⟨⟨⟨⟨⟨H11, H12⟩, hp4.1⟩, ⟨H14,
      H15⟩, H16⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H12 rfl, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H15)
  have hx2 : P.pow x q ≠ 0 := (L.pow_ne H11)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H15)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (f * X1) = X3 at *
  generalize P.pow X3 m = X4 at *
  generalize P.pow (d + e * X2) p = X5 at *
  generalize I.ln (c * X5) = X6 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction.heads rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction.heads],
      fun E _ => rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction.heads rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Integration by parts of (f x)^m (a + b log(c (d + e x^n)^p)). -/
theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.conditions rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.body
        rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.result rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hp5 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p *
      (d + e * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, H11, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H12)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) p = X3 at *
  generalize I.ln (c * X3) = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.heads rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.heads], fun E _ => rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws
      (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.heads rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Integration by parts of log(c (d + e x^n)^p). -/
theorem rubi03_04Rule002LogOfBinomialPowerReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule002LogOfBinomialPowerReductionListCopy.conditions rubi03_04Rule002LogOfBinomialPowerReductionListCopy.body
        rubi03_04Rule002LogOfBinomialPowerReductionListCopy.result rubi03_04Rule002LogOfBinomialPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule002LogOfBinomialPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule002LogOfBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p *
      (d + e * P.pow x n)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp2.2, and_true]
  refine ⟨⟨H6, H6, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H6, H7⟩, H8⟩, fun _ => FunctionHasDerivativeAt.ln lc H8 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H7)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_04Rule002LogOfBinomialPowerReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_04Rule002LogOfBinomialPowerReductionListCopy.heads rubi03_04Rule002LogOfBinomialPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule002LogOfBinomialPowerReductionListCopy.heads], fun E _ => rubi03_04Rule002LogOfBinomialPowerReductionListCopy_holds_of_laws
      (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule002LogOfBinomialPowerReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_04Rule002LogOfBinomialPowerReductionListCopy.heads rubi03_04Rule002LogOfBinomialPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule002LogOfBinomialPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule002LogOfBinomialPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
