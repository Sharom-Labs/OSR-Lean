module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules001To020
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 5.3.5 #7. -/
theorem rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.conditions rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.body
        rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.result rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k2 : 𝕜)) (r := (e + f * x) ^ k2) k2
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hn1 : a + I.arctan (c + d * x) * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7)
      (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c + d * x)) (e := (k1 : 𝕜)) (r := (a + I.arctan
      (c + d * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x) = (a + I.arctan (c + d * x) * b) by ring, ])
  have hz1 : (e + f * x) ^ (k2 + 1) = (e + f * x) ^ k2 * (e + f * x) := zpow_eq_of_exponent_shift (n := k2)
      (L.pow.ne_zero _ _ H5) 1 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero,
      zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k2 : 𝕜) + 1) (r := (e + f * x) ^ k2 * (e + f * x))
      (k2 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp4 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k2 : 𝕜) + 1 + -1) (r := (e + f * x) ^ k2) k2
      ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  have hz2 : (a + I.arctan (c + d * x) * b) ^ (k1 - 1) = (a + I.arctan (c + d * x) * b) ^ k1 *
      (a + I.arctan (c + d * x) * b)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only
      [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c + d * x)) (e := (k1 : 𝕜) + -1) (r := (a + I.arctan
      (c + d * x) * b) ^ k1 * (a + I.arctan (c + d * x) * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x) = (a + I.arctan (c + d * x) * b) by ring, hz2])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c + d * x)) (e := (k1 : 𝕜) + -1 * 1) (r :=
      (a + I.arctan (c + d * x) * b) ^ k1 * (a + I.arctan (c + d * x) * b)⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x) = (a + I.arctan (c + d * x) * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : f * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show f * ((k2 : 𝕜) + 1) = f * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H1) (hn2)
  refine ⟨⟨⟨hp3.1, H6, hp6.1⟩, (ac.ne _ H6)⟩, ⟨⟨⟨⟨hp3.1, H6, hp2.1⟩, hn3⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H6 rfl⟩, ?_⟩
  have hn4 : a + I.arctan (c + d * x) * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx1 : 1 + (c + d * x) ^ 2 ≠ 0 := (ac.ne _ H6)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.arctan (c + d * x) = X1 at *
  generalize (e + f * x) ^ k2 = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD2 : 1 + (c + d * x) ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.heads rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.heads], fun E _ => rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy_holds_of_laws
      (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.heads rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- RUBI 5.3.5 #8. -/
theorem rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction_holds_of_laws (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.conditions rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.body rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.result rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k2 : 𝕜)) (r := (e + f * x) ^ k2) k2
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hn1 : a + I.arctan (c + d * x)⁻¹ * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c + d * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.arctan
      (c + d * x)⁻¹ * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x)⁻¹ = (a + I.arctan (c + d * x)⁻¹ * b) by ring, ])
  have hz1 : (e + f * x) ^ (k2 + 1) = (e + f * x) ^ k2 * (e + f * x) := zpow_eq_of_exponent_shift (n := k2)
      (L.pow.ne_zero _ _ H5) 1 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero,
      zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k2 : 𝕜) + 1) (r := (e + f * x) ^ k2 * (e + f * x))
      (k2 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp4 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k2 : 𝕜) + 1 + -1) (r := (e + f * x) ^ k2) k2
      ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  have hz2 : (a + I.arctan (c + d * x)⁻¹ * b) ^ (k1 - 1) = (a + I.arctan (c + d * x)⁻¹ * b) ^ k1 *
      (a + I.arctan (c + d * x)⁻¹ * b)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only
      [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c + d * x)⁻¹) (e := (k1 : 𝕜) + -1) (r :=
      (a + I.arctan (c + d * x)⁻¹ * b) ^ k1 * (a + I.arctan (c + d * x)⁻¹ * b)⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x)⁻¹ = (a + I.arctan (c + d * x)⁻¹ * b) by ring, hz2])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c + d * x)⁻¹) (e := (k1 : 𝕜) + -1 * 1) (r :=
      (a + I.arctan (c + d * x)⁻¹ * b) ^ k1 * (a + I.arctan (c + d * x)⁻¹ * b)⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x)⁻¹ = (a + I.arctan (c + d * x)⁻¹ * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H7) (by
    rw [show 1 + (c + d * x)⁻¹ ^ 2 = (c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1) * (1 /
        (c + d * x) ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : 1 + (c + d * x) ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn5 : f * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show f * ((k2 : 𝕜) + 1) = f * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H1) (hn4)
  refine ⟨⟨⟨hp3.1, ⟨H6, H7⟩, hp6.1⟩, hn3⟩, ⟨⟨⟨⟨hp3.1, ⟨H6, H7⟩, hp2.1⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H7 rfl⟩, ?_⟩
  have hn6 : a + I.arctan (c + d * x)⁻¹ * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx1 : 1 + (c + d * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H7)
  have hn7 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hr : (1 + (c + d * x)⁻¹ ^ 2)⁻¹ = (c + d * x) ^ 2 * (1 + (c + d * x) ^ 2)⁻¹ :=
    (eq_inv_of_mul_eq_one_left (by field_simp <;> ring)).symm
  simp only [hr]
  generalize I.arctan (c + d * x)⁻¹ = X1 at *
  generalize (e + f * x) ^ k2 = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD4 : (k2 : 𝕜) + 1 = D4 at *
  generalize c + d * x = D2 at *
  generalize eD5 : 1 + D2 ^ 2 = D5 at *
  field_simp
  subst eD1 eD4 eD5
  ring

theorem rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.heads rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.heads], fun E _ => rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.heads rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
