module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRules014To015OfLinearPowerByReduction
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

/-- integration.rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy. -/
theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy.conditions rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy.body
        rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy.result rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "A" = A, env "B" = B, env "e" = e,
      env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, ⟨H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := m + 1) (r := P.pow (f + g * x) m *
      (f + g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := m + 1 + -1) (r := P.pow (f + g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := (a + b * x) * (c + d * x)⁻¹) (e := n + -1) (r := P.pow ((a + b * x) *
      (c + d * x)⁻¹) n * ((a + b * x) * (c + d * x)⁻¹)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : a + b * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show (a + b * x) * (c + d * x)⁻¹ = (a + b * x) * (1 / (c + d * x)) by (field_simp <;> ring),
        h, zero_mul])
  have hn2 : (a + b * x) * (c + d * x) ≠ 0 := by
    rw [show (a + b * x) * (c + d * x) = (a + b * x) * (c + d * x) by ring]
    exact mul_ne_zero (hn1) (H12)
  have hn3 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn4 : g * (m + 1) ≠ 0 := by
    rw [show g * (m + 1) = g * (m + 1) by ring]
    exact mul_ne_zero (H4) (hn3)
  refine ⟨⟨hp1.1, hn2⟩, ⟨⟨⟨⟨hp1.1, ⟨H12, H13⟩, H14⟩, hn4⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.ln lc H14 rfl⟩,
      ?_⟩
  have hx1 : P.pow ((a + b * x) * (c + d * x)⁻¹) n ≠ 0 := (L.pow_ne H13)
  have hn5 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : m + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (f + g * x) m = X1 at *
  generalize P.pow ((a + b * x) * (c + d * x)⁻¹) n = X2 at *
  generalize I.ln (e * X2) = X3 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy.heads rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy.heads], fun E _ => rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy_holds_of_laws
      (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy.heads rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- RUBI 3.2.1 #2. -/
theorem rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction.conditions rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction.body rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction.result rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "d" = d, env "mn" = mn, env "p" = p at *
  obtain ⟨hq1, H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : mn = -n := by linear_combination hq1
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := n + -1) (r := P.pow (a + b * x) n * (a + b * x)⁻¹) 1
      (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := n) (r := (P.pow (c + d * x) (-n))⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := n + -1) (r := (P.pow (c + d * x) (-n))⁻¹ *
      (c + d * x)⁻¹) (-1) (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, inv_inv, and_true]
  have hp4 := L.pow_eq_of_zpow_eq (v := A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n))) (e :=
      (k1 : 𝕜)) (r := (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n))) ^ k1) k1
      (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (rfl)
  have hz1 : (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n))) ^ (k1 - 1) =
      (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n))) ^ k1 * (A + B * I.ln
      (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n)))⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero,
      zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n))) (e :=
      (k1 : 𝕜) + -1) (r := (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n))) ^ k1 *
      (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n)))⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hp6 := L.pow_eq_of_zpow_eq (v := A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n))) (e :=
      (k1 : 𝕜) + -1 * 1) (r := (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x)
      (-n))) ^ k1 * (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n)))⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, and_true]
  have H9' := And.intro hp2.1 (inv_ne_zero (L.pow_ne H9))
  refine ⟨⟨⟨⟨⟨H8, H9'⟩, H10⟩, hp6.1⟩, (L.pow.ne_zero _ _ H9)⟩, ⟨⟨⟨⟨⟨⟨H8, H9'⟩, H10⟩, hp4.1⟩, H4⟩, H4⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow (a + b * x) n ≠ 0 := (L.pow_ne H8)
  have hx2 : P.pow (c + d * x) (-n) ≠ 0 := (L.pow_ne H9)
  have hx3 : A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n)) ≠ 0 :=
      (L.pow.ne_zero _ _ H11)
  have hx4 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (a + b * x) n = X1 at *
  generalize P.pow (c + d * x) (-n) = X2 at *
  generalize I.ln (e * X1 * X2) = X3 at *
  generalize (A + B * X3) ^ k1 = X4 at *
  generalize eD1 : A + B * X3 = D1 at *
  generalize eD2 : a + b * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction.heads rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction.heads], fun E _ => rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction.heads rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- RUBI 3.2.1 #1. -/
theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.conditions rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.body rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.result rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := (a + b * x) * (c + d * x)⁻¹) (e := n + -1) (r := P.pow ((a + b * x) *
      (c + d * x)⁻¹) n * ((a + b * x) * (c + d * x)⁻¹)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hp2 := L.pow_eq_of_zpow_eq (v := A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n)) (e :=
      (k1 : 𝕜)) (r := (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n)) ^ k1) k1
      (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz1 : (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n)) ^ (k1 - 1) = (A + B * I.ln
      (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n)) ^ k1 * (A + B * I.ln (e * P.pow ((a + b * x) *
      (c + d * x)⁻¹) n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
      (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
      mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n)) (e :=
      (k1 : 𝕜) + -1) (r := (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n)) ^ k1 *
      (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n))⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hp4 := L.pow_eq_of_zpow_eq (v := A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n)) (e :=
      (k1 : 𝕜) + -1 * 1) (r := (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n)) ^ k1 *
      (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n))⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨⟨H7, H8⟩, H9⟩, hp4.1⟩, H7⟩, ⟨⟨⟨⟨⟨⟨H7, H8⟩, H9⟩, hp2.1⟩, H4⟩, H4⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow ((a + b * x) * (c + d * x)⁻¹) n ≠ 0 := (L.pow_ne H8)
  have hx2 : A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn1 : a + b * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show (a + b * x) * (c + d * x)⁻¹ = (a + b * x) * (1 / (c + d * x)) by (field_simp <;> ring),
        h, zero_mul])
  have hn2 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow ((a + b * x) * (c + d * x)⁻¹) n = X1 at *
  generalize I.ln (e * X1) = X2 at *
  generalize (A + B * X2) ^ k1 = X3 at *
  generalize eD1 : A + B * X2 = D1 at *
  generalize eD2 : a + b * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.heads rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.heads], fun E _ => rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.heads rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.heads rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.heads], fun E _ => rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.heads rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
