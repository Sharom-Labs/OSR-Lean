module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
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

/-- integration.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction. -/
theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction.conditions
        rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction.body rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction.result
        rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction) rfl (by decide) fun
      env hc x hF => ?_
  simp only [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hp2 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1) (r := P.pow (a + b * I.ln
      (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1 * 1) (r := P.pow
      (a + b * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  have hn1 : d + e * x ≠ 0 := fun h => H9 (by linear_combination (d + e * x) * h)
  have hn2 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H6, H7⟩, hp3.1⟩, hn2⟩, ⟨⟨⟨⟨⟨H6, H7⟩, H8⟩, mul_ne_zero (H4) (hn2)⟩, H4⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H7 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction.heads rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction.heads],
      fun E _ => rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction.heads rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
