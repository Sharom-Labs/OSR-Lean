module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, Ho1, Ho2, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 2) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x)) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (d * I.sin (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 2 + -1) (r := P.pow
      (d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * d * f * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a * d * f * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * a * d * f * ((k2 : 𝕜) + 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H3)) (H2)) (hn1)
  have hn3 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : a ^ 2 * b * d ^ 2 * f * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a ^ 2 * b * d ^ 2 * f * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) = (1 / 4) *
        ((k2 : 𝕜) + 2) * b * f * a ^ 2 * d ^ 2 * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hn1)) (H5)) (H2)) (pow_ne_zero _ H4)) (pow_ne_zero _ H3)) (hn3)
  have hn5 : a ^ 2 * b * d * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a ^ 2 * b * d * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) = (1 / 4) *
        ((k2 : 𝕜) + 2) * b * d * a ^ 2 * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, ⟨hp3.1, hp2.1⟩, hn4⟩, hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (a ^ 3 * I.sin (e + f * x) * (k2 : 𝕜) ^ 2 + 6 * a ^ 3 * I.sin
      (e + f * x) * (k2 : 𝕜) + 8 * a ^ 3 * I.sin (e + f * x) + a ^ 2 * b * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) * (k2 : 𝕜) + 2 * a ^ 2 * b * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) + 2 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (k2 : 𝕜) + 4 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + a ^ 2 * b * I.sin (e + f * x) ^ 2 * (k2 : 𝕜) ^ 2 + 6 * a ^ 2 * b * I.sin
      (e + f * x) ^ 2 * (k2 : 𝕜) + 8 * a ^ 2 * b * I.sin (e + f * x) ^ 2 - a * b ^ 2 * I.sin
      (e + f * x) * (k1 : 𝕜) ^ 2 - 2 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) *
      (k2 : 𝕜) - 10 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) - a * b ^ 2 * I.sin (e + f * x) *
      (k2 : 𝕜) ^ 2 - 10 * a * b ^ 2 * I.sin (e + f * x) * (k2 : 𝕜) - 24 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 - 2 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) * (k2 : 𝕜) - 10 * b ^ 3 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - b ^ 3 * I.sin (e + f * x) ^ 2 * (k2 : 𝕜) ^ 2 - 10 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (k2 : 𝕜) - 24 * b ^ 3 * I.sin (e + f * x) ^ 2))) / (b * ((k1 : 𝕜) + 2) *
      ((k2 : 𝕜) + 2) * a ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn6 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  have hn7 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn3)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  rw [show (k2 : 𝕜) + 2 = 2 * ((k2 : 𝕜) / 2 + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k2 : 𝕜) / 2) = X2 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k2 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, Ho1, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 2) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x)) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (d * I.sin (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b ^ 2 * d * f * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a * b ^ 2 * d * f * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * a * d * f *
        ((k1 : 𝕜) + 2) * b ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H4))
        (H3)) (hn1)) (pow_ne_zero _ H7)
  have hn3 : (k1 : 𝕜) + (k2 : 𝕜) + 8 ≠ 0 := fun h => H2 (by linear_combination (1 / 2) * h)
  have hn4 : a * b ^ 2 * ((k1 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4) ≠ 0 := by
    rw [show a * b ^ 2 * ((k1 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4) =
        (1 / 4) * a * b ^ 2 * ((k1 : 𝕜) + (k2 : 𝕜) + 8) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6))
        (pow_ne_zero _ H7)) (hn3)) (hn1)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, ⟨hp3.1, hp2.1⟩, mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (H7)) (H4)) (H3)) (H2)⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (a ^ 3 * (k2 : 𝕜) ^ 2 + 8 * a ^ 3 *
      (k2 : 𝕜) + 12 * a ^ 3 + 2 * a ^ 2 * b * I.sin (e + f * x) * (k1 : 𝕜) + a ^ 2 * b * I.sin
      (e + f * x) * (k2 : 𝕜) ^ 2 + 8 * a ^ 2 * b * I.sin (e + f * x) *
      (k2 : 𝕜) + 16 * a ^ 2 * b * I.sin (e + f * x) - a * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - a * b ^ 2 * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) *
      (k2 : 𝕜) - 10 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) - 2 * a * b ^ 2 * I.cos
      (e + f * x) ^ 2 * (k2 : 𝕜) - 16 * a * b ^ 2 * I.cos (e + f * x) ^ 2 + 2 * a * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) + 4 * a * b ^ 2 * I.sin (e + f * x) ^ 2 - a * b ^ 2 *
      (k1 : 𝕜) ^ 2 - 2 * a * b ^ 2 * (k1 : 𝕜) * (k2 : 𝕜) - 12 * a * b ^ 2 * (k1 : 𝕜) - a * b ^ 2 *
      (k2 : 𝕜) ^ 2 - 12 * a * b ^ 2 * (k2 : 𝕜) - 32 * a * b ^ 2 - b ^ 3 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 - 2 * b ^ 3 * I.sin (e + f * x) * (k1 : 𝕜) * (k2 : 𝕜) - 12 * b ^ 3 * I.sin
      (e + f * x) * (k1 : 𝕜) - b ^ 3 * I.sin (e + f * x) * (k2 : 𝕜) ^ 2 - 12 * b ^ 3 * I.sin
      (e + f * x) * (k2 : 𝕜) - 32 * b ^ 3 * I.sin (e + f * x))) / (a * ((k1 : 𝕜) + 2) * b ^ 2 *
      ((k1 : 𝕜) + (k2 : 𝕜) + 8))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn5 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  rw [show (k1 : 𝕜) + (k2 : 𝕜) + 8 = 2 * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k2 : 𝕜) / 2) = X2 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
