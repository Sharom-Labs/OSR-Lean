module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Fourth cosine power recurrences with two arbitrary orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.conditions rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.body rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H4, H5, H2, hm, hn⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (d * I.sin
      (e + f * x)) n * (d * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.sin (e + f * x)) (e := n + 2) (r := P.pow (d * I.sin
      (e + f * x)) n * (d * I.sin (e + f * x)) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (d * I.sin (e + f * x)) n) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := d * I.sin (e + f * x)) (e := n + 2 + -1) (r := P.pow
      (d * I.sin (e + f * x)) n * (d * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have H3 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H6)).1
  have hn1 : 2 * n + 2 ≠ 0 := fun h => hn (by linear_combination (1 / 2) * h)
  have hn2 : a * d * f * (n + 1) ≠ 0 := by
    rw [show a * d * f * (n + 1) = (1 / 2) * a * d * f * ((2 * n) + 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H3)) (H2)) (hn1)
  have hn3 : 2 * m + 2 ≠ 0 := fun h => hm (by linear_combination (1 / 2) * h)
  have hn4 : a ^ 2 * b * d ^ 2 * f * (n + 1) * (m + 1) ≠ 0 := by
    rw [show a ^ 2 * b * d ^ 2 * f * (n + 1) * (m + 1) = (1 / 4) *
        ((2 * n) + 2) * b * f * a ^ 2 * d ^ 2 * ((2 * m) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hn1)) (H5)) (H2)) (pow_ne_zero _ H4)) (pow_ne_zero _ H3)) (hn3)
  have hn5 : a ^ 2 * b * d * (n + 1) * (m + 1) ≠ 0 := by
    rw [show a ^ 2 * b * d * (n + 1) * (m + 1) = (1 / 4) *
        ((2 * n) + 2) * b * d * a ^ 2 * ((2 * m) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, ⟨hp3.1, hp2.1⟩, hn4⟩, hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (d * I.sin
      (e + f * x)) n * (a ^ 3 * I.sin (e + f * x) * (2 * n) ^ 2 + 6 * a ^ 3 * I.sin
      (e + f * x) * (2 * n) + 8 * a ^ 3 * I.sin (e + f * x) + a ^ 2 * b * I.cos (e + f * x) ^ 2 *
      (2 * m) * (2 * n) + 2 * a ^ 2 * b * I.cos (e + f * x) ^ 2 *
      (2 * m) + 2 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (2 * n) + 4 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + a ^ 2 * b * I.sin (e + f * x) ^ 2 * (2 * n) ^ 2 + 6 * a ^ 2 * b * I.sin
      (e + f * x) ^ 2 * (2 * n) + 8 * a ^ 2 * b * I.sin (e + f * x) ^ 2 - a * b ^ 2 * I.sin
      (e + f * x) * (2 * m) ^ 2 - 2 * a * b ^ 2 * I.sin (e + f * x) * (2 * m) *
      (2 * n) - 10 * a * b ^ 2 * I.sin (e + f * x) * (2 * m) - a * b ^ 2 * I.sin (e + f * x) *
      (2 * n) ^ 2 - 10 * a * b ^ 2 * I.sin (e + f * x) * (2 * n) - 24 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.sin (e + f * x) ^ 2 * (2 * m) ^ 2 - 2 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (2 * m) * (2 * n) - 10 * b ^ 3 * I.sin (e + f * x) ^ 2 *
      (2 * m) - b ^ 3 * I.sin (e + f * x) ^ 2 * (2 * n) ^ 2 - 10 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (2 * n) - 24 * b ^ 3 * I.sin (e + f * x) ^ 2))) / (b * ((2 * m) + 2) *
      ((2 * n) + 2) * a ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn6 : n + 1 ≠ 0 := by
    rw [show n + 1 = (1 / 2) * ((2 * n) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  have hn7 : m + 1 ≠ 0 := by
    rw [show m + 1 = (1 / 2) * ((2 * m) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn3)
  rw [show (2 * m) + 2 = 2 * (m + 1) by ring]
  rw [show (2 * n) + 2 = 2 * (n + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize P.pow (a + b * X1) m = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 4)) (.int 0)] }

theorem rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.conditions rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.body rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H6, H7, H3, hm, H2⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (d * I.sin
      (e + f * x)) n * (d * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 2) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x)) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (d * I.sin (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have H4 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H8)).1
  have hn1 : 2 * m + 2 ≠ 0 := fun h => hm (by linear_combination (1 / 2) * h)
  have hn2 : a * b ^ 2 * d * f * (m + 1) ≠ 0 := by
    rw [show a * b ^ 2 * d * f * (m + 1) = (1 / 2) * a * d * f *
        ((2 * m) + 2) * b ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H4))
        (H3)) (hn1)) (pow_ne_zero _ H7)
  have hn3 : (2 * m) + (2 * n) + 8 ≠ 0 := fun h => H2 (by linear_combination (1 / 2) * h)
  have hn4 : a * b ^ 2 * (m + 1) * (m + n + 4) ≠ 0 := by
    rw [show a * b ^ 2 * (m + 1) * (m + n + 4) =
        (1 / 4) * a * b ^ 2 * ((2 * m) + (2 * n) + 8) * ((2 * m) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6))
        (pow_ne_zero _ H7)) (hn3)) (hn1)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, ⟨hp3.1, hp2.1⟩, mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (H7)) (H4)) (H3)) (H2)⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (d * I.sin
      (e + f * x)) n * (a ^ 3 * (2 * n) ^ 2 + 8 * a ^ 3 *
      (2 * n) + 12 * a ^ 3 + 2 * a ^ 2 * b * I.sin (e + f * x) * (2 * m) + a ^ 2 * b * I.sin
      (e + f * x) * (2 * n) ^ 2 + 8 * a ^ 2 * b * I.sin (e + f * x) *
      (2 * n) + 16 * a ^ 2 * b * I.sin (e + f * x) - a * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (2 * m) ^ 2 - a * b ^ 2 * I.cos (e + f * x) ^ 2 * (2 * m) *
      (2 * n) - 10 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * (2 * m) - 2 * a * b ^ 2 * I.cos
      (e + f * x) ^ 2 * (2 * n) - 16 * a * b ^ 2 * I.cos (e + f * x) ^ 2 + 2 * a * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (2 * m) + 4 * a * b ^ 2 * I.sin (e + f * x) ^ 2 - a * b ^ 2 *
      (2 * m) ^ 2 - 2 * a * b ^ 2 * (2 * m) * (2 * n) - 12 * a * b ^ 2 * (2 * m) - a * b ^ 2 *
      (2 * n) ^ 2 - 12 * a * b ^ 2 * (2 * n) - 32 * a * b ^ 2 - b ^ 3 * I.sin (e + f * x) *
      (2 * m) ^ 2 - 2 * b ^ 3 * I.sin (e + f * x) * (2 * m) * (2 * n) - 12 * b ^ 3 * I.sin
      (e + f * x) * (2 * m) - b ^ 3 * I.sin (e + f * x) * (2 * n) ^ 2 - 12 * b ^ 3 * I.sin
      (e + f * x) * (2 * n) - 32 * b ^ 3 * I.sin (e + f * x))) / (a * ((2 * m) + 2) * b ^ 2 *
      ((2 * m) + (2 * n) + 8))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn5 : m + 1 ≠ 0 := by
    rw [show m + 1 = (1 / 2) * ((2 * m) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (2 * m) + 2 = 2 * (m + 1) by ring]
  rw [show (2 * m) + (2 * n) + 8 = 2 * (m + n + 4) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize P.pow (a + b * X1) m = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : m + n + 4 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
