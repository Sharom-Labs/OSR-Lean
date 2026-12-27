module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules001To016
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules012To022
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_02_03.ProofsRules013To022OfPowerOfLogOfPowerOfTwoLinearPowers
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- integration.rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy. -/
theorem rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy.conditions rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy.body
        rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy.result rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨H1, H2, ⟨k1, rfl⟩, Hg1, Ho1, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨⟨H10, H11⟩, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := p + -1) (r := P.pow (a + b * x) p * (a + b * x)⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := q + -1) (r := P.pow (c + d * x) q * (c + d * x)⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hp3 := L.shift (v := f * P.pow (a + b * x) p * P.pow (c + d * x) q) (e := r + -1) (r := P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r * (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp3.2, and_true]
  have hp4 := L.pow_eq_of_zpow_eq (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜)) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by push_cast; ring) (rfl)
  have hz1 : I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ^ (k1 - 1) = I.ln
      (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H14) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero,
      zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜) + -1) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz1)
  have hp6 := L.pow_eq_of_zpow_eq (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜) + -1 * 1) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨⟨⟨H10, H11⟩, H12⟩, H13⟩, hp6.1⟩, ⟨⟨⟨⟨H10, H11⟩, H12⟩, H13⟩, hp6.1⟩,
      (L.pow.ne_zero _ _ H11)⟩, ⟨⟨⟨⟨⟨⟨⟨H10, H11⟩, H12⟩, H13⟩, hp4.1⟩, H5⟩, H5⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r ≠ 0 := (L.pow_ne H12)
  have hx2 : P.pow (a + b * x) p ≠ 0 := (L.pow_ne H10)
  have hx3 : P.pow (c + d * x) q ≠ 0 := (L.pow_ne H11)
  have hx4 : I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ≠ 0 :=
      (L.pow.ne_zero _ _ H14)
  have hx5 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (a + b * x) p = X1 at *
  generalize P.pow (c + d * x) q = X2 at *
  generalize P.pow (f * X1 * X2) r = X3 at *
  generalize I.ln (e * X3) = X4 at *
  generalize X4 ^ k1 = X5 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy.heads rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy.heads], fun E _ => rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy_holds_of_laws
      (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy.heads rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- integration.rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy. -/
theorem rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy.conditions rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy.body
        rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy.result rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "m" = m, env "e" = e, env "f" = f, env "a" = a,
      env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "r" = r at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨H12, ⟨⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hp1 := L.shift (v := g + h₀ * x) (e := m + 1) (r := P.pow (g + h₀ * x) m *
      (g + h₀ * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g + h₀ * x) (e := m + 1 + -1) (r := P.pow (g + h₀ * x) m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x) (e := p + -1) (r := P.pow (a + b * x) p * (a + b * x)⁻¹) 1
      (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := q + -1) (r := P.pow (c + d * x) q * (c + d * x)⁻¹) 1
      (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hp5 := L.shift (v := f * P.pow (a + b * x) p * P.pow (c + d * x) q) (e := r + -1) (r := P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r * (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : h₀ * (m + 1) ≠ 0 := by
    rw [show h₀ * (m + 1) = h₀ * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨hp1.1, (L.pow.ne_zero _ _ H13)⟩, hp1.1, (L.pow.ne_zero _ _ H14)⟩, ⟨⟨⟨⟨⟨hp1.1, ⟨⟨H13,
      H14⟩, H15⟩, H16⟩, hn2⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  have hx1 : P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r ≠ 0 := (L.pow_ne H15)
  have hx2 : P.pow (a + b * x) p ≠ 0 := (L.pow_ne H13)
  have hx3 : P.pow (c + d * x) q ≠ 0 := (L.pow_ne H14)
  have hx4 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g + h₀ * x) m = X1 at *
  generalize P.pow (a + b * x) p = X2 at *
  generalize P.pow (c + d * x) q = X3 at *
  generalize P.pow (f * X2 * X3) r = X4 at *
  generalize I.ln (e * X4) = X5 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy.heads rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy.heads], fun E _ => rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy_holds_of_laws
      (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy.heads rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- integration.rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction. -/
theorem rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction.conditions rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction.body
        rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction.result rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "m" = m, env "e" = e, env "f" = f, env "a" = a,
      env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨H12, ⟨⟨⟨H13, H14⟩, H15⟩, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := g + h₀ * x) (e := m + 1) (r := P.pow (g + h₀ * x) m *
      (g + h₀ * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g + h₀ * x) (e := m + 1 + -1) (r := P.pow (g + h₀ * x) m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x) (e := p + -1) (r := P.pow (a + b * x) p * (a + b * x)⁻¹) 1
      (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := q + -1) (r := P.pow (c + d * x) q * (c + d * x)⁻¹) 1
      (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hp5 := L.shift (v := f * P.pow (a + b * x) p * P.pow (c + d * x) q) (e := r + -1) (r := P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r * (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, and_true]
  have hp6 := L.pow_eq_of_zpow_eq (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜)) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1) k1 (L.pow.ne_zero _ _ H17)
      (by push_cast; ring) (rfl)
  have hz1 : I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ^ (k1 - 1) = I.ln
      (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H17) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero,
      zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜) + -1) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜) + -1 * 1) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : h₀ * (m + 1) ≠ 0 := by
    rw [show h₀ * (m + 1) = h₀ * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨⟨hp1.1, ⟨⟨⟨H13, H14⟩, H15⟩, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨hp1.1, ⟨⟨⟨H13,
      H14⟩, H15⟩, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H14)⟩, ⟨⟨⟨⟨⟨hp1.1, ⟨⟨⟨H13, H14⟩, H15⟩, H16⟩,
      hp6.1⟩, hn2⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  have hx1 : P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r ≠ 0 := (L.pow_ne H15)
  have hx2 : P.pow (a + b * x) p ≠ 0 := (L.pow_ne H13)
  have hx3 : P.pow (c + d * x) q ≠ 0 := (L.pow_ne H14)
  have hx4 : I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ≠ 0 :=
      (L.pow.ne_zero _ _ H17)
  have hx5 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g + h₀ * x) m = X1 at *
  generalize P.pow (a + b * x) p = X2 at *
  generalize P.pow (c + d * x) q = X3 at *
  generalize P.pow (f * X2 * X3) r = X4 at *
  generalize I.ln (e * X4) = X5 at *
  generalize X5 ^ k1 = X6 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction.heads rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction.heads],
      fun E _ => rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction.heads rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads], fun E _ => rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- RUBI 3.2.3 #8. -/
theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy.conditions rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy.body
        rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy.result rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "s" = s, env "t" = t, env "i" = i, env "g" = g, env "h" = h₀, env "n" = n,
      env "m" = m, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "r" = r, env "j" = j, env "k" = k at *
  obtain ⟨H1, hq1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13⟩ := hc
  obtain rfl : j = g * k / h₀ := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨⟨H14, H15⟩, H16⟩, ⟨⟨H17, H18⟩, H19⟩, H20⟩, H21⟩ := hF
  have hp1 := L.shift (v := g + h₀ * x) (e := n + -1) (r := P.pow (g + h₀ * x) n * (g + h₀ * x)⁻¹) 1
      (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := p + -1) (r := P.pow (a + b * x) p * (a + b * x)⁻¹) 1
      (-1) H17 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := q + -1) (r := P.pow (c + d * x) q * (c + d * x)⁻¹) 1
      (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : I.ln (i * P.pow (g + h₀ * x) n) * t + s ≠ 0 := fun h => (L.pow.ne_zero _ _ H16)
      (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := s + t * I.ln (i * P.pow (g + h₀ * x) n)) (e := (k1 : 𝕜)) (r := (I.ln
      (i * P.pow (g + h₀ * x) n) * t + s) ^ k1) k1 (L.pow.ne_zero _ _ H16)
      (by push_cast; ring) (by
      rw [show s + t * I.ln (i * P.pow (g + h₀ * x) n) = (I.ln (i * P.pow (g + h₀ * x) n) * t + s)
          by ring, ])
  have hz1 : (I.ln (i * P.pow (g + h₀ * x) n) * t + s) ^ (k1 + 1) = (I.ln (i * P.pow
      (g + h₀ * x) n) * t + s) ^ k1 * (I.ln (i * P.pow (g + h₀ * x) n) * t + s) := zpow_eq_of_exponent_shift (n :=
      k1) hn1 1 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
      pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := s + t * I.ln (i * P.pow (g + h₀ * x) n)) (e := (k1 : 𝕜) + 1) (r :=
      (I.ln (i * P.pow (g + h₀ * x) n) * t + s) ^ k1 * (I.ln (i * P.pow (g + h₀ * x) n) * t + s))
      (k1 + 1) ((L.pow.ne_zero _ _ H16))
      (by push_cast; ring) (by
      rw [show s + t * I.ln (i * P.pow (g + h₀ * x) n) = (I.ln (i * P.pow (g + h₀ * x) n) * t + s)
          by ring, hz1])
  have hp6 := L.pow_eq_of_zpow_eq (v := s + t * I.ln (i * P.pow (g + h₀ * x) n)) (e := (k1 : 𝕜) + 1 + -1)
      (r := (I.ln (i * P.pow (g + h₀ * x) n) * t + s) ^ k1) k1 ((L.pow.ne_zero _ _ H16))
      (by push_cast; ring) (by
      rw [show s + t * I.ln (i * P.pow (g + h₀ * x) n) = (I.ln (i * P.pow (g + h₀ * x) n) * t + s)
          by ring, ])
  have hp7 := L.shift (v := f * P.pow (a + b * x) p * P.pow (c + d * x) q) (e := r + -1) (r := P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r * (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q)⁻¹) 1 (-1) H19 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : k * n * t * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show k * n * t * ((k1 : 𝕜) + 1) = k * n * t * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H13) (H5)) (H2)) (hn2)
  refine ⟨⟨⟨⟨⟨H14, H15⟩, hp5.1⟩, (L.pow.ne_zero _ _ H17)⟩, ⟨⟨H14, H15⟩, hp5.1⟩,
      (L.pow.ne_zero _ _ H18)⟩, ⟨⟨⟨⟨⟨⟨⟨H14, H15⟩, hp5.1⟩, ⟨⟨H17, H18⟩, H19⟩, H20⟩, hn3⟩, hn3⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H15 rfl, fun _ => FunctionHasDerivativeAt.ln lc H20 rfl⟩, ?_⟩
  have hx1 : P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r ≠ 0 := (L.pow_ne H19)
  have hx2 : P.pow (a + b * x) p ≠ 0 := (L.pow_ne H17)
  have hx3 : P.pow (c + d * x) q ≠ 0 := (L.pow_ne H18)
  have hx4 : P.pow (g + h₀ * x) n ≠ 0 := (L.pow_ne H14)
  have hx5 : g + h₀ * x ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx6 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hx7 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H18)
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (g + h₀ * x) n = X1 at *
  generalize P.pow (a + b * x) p = X2 at *
  generalize P.pow (c + d * x) q = X3 at *
  generalize I.ln (i * X1) = X4 at *
  generalize P.pow (f * X2 * X3) r = X5 at *
  generalize (X4 * t + s) ^ k1 = X6 at *
  generalize I.ln (e * X5) = X7 at *
  generalize eD1 : g + h₀ * x = D1 at *
  generalize eD2 : a + b * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  generalize eD4 : (k1 : 𝕜) + 1 = D4 at *
  generalize eD5 : g * k / h₀ + k * x = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy.heads rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy.heads], fun E _ => rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy_holds_of_laws
      (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy.heads rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
