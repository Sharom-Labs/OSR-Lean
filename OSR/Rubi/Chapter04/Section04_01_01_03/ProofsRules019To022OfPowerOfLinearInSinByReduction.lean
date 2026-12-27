module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.conditions rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.body rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.result rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H7 (by linear_combination I.tan (e + f * x) ^ 3 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : I.sin (e + f * x) ^ 3 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 3 = I.sin (e + f * x) ^ 3 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn5 : 3 * a ^ 2 * b * f * ((k1 : 𝕜) / 2 + 1) * I.sin (e + f * x) ^ 2 ≠ 0 := by
    rw [show 3 * a ^ 2 * b * f * ((k1 : 𝕜) / 2 + 1) * I.sin (e + f * x) ^ 2 = (3 / 2) * b * f *
        ((k1 : 𝕜) + 2) * a ^ 2 * I.sin (e + f * x) ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))
        (hn4)) (pow_ne_zero _ H2)) (pow_ne_zero _ hn2)
  have hn6 : 3 * a ^ 2 * b * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 3 * a ^ 2 * b * ((k1 : 𝕜) / 2 + 1) = (3 / 2) * b * ((k1 : 𝕜) + 2) * a ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn4)) (pow_ne_zero _ H2)
  refine ⟨⟨hp1.1, hn3⟩, ⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4))
      (hn3)⟩, hp1.1, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 + I.sin (e + f * x) ^ 2) * (24 * a ^ 3 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) + 24 * a ^ 3 * I.sin (e + f * x) ^ 3 - 24 * a ^ 3 * I.sin
      (e + f * x) - 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + 12 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) ^ 2 + 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) + 12 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * b * I.sin (e + f * x) ^ 4 - 24 * a ^ 2 * b * I.sin
      (e + f * x) ^ 2 - a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 + 6 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) - 8 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) - a * b ^ 2 * I.sin
      (e + f * x) ^ 3 * (k1 : 𝕜) ^ 2 + 6 * a * b ^ 2 * I.sin (e + f * x) ^ 3 *
      (k1 : 𝕜) - 8 * a * b ^ 2 * I.sin (e + f * x) ^ 3 + a * b ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 - 6 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) + 8 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 6 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - 8 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 - b ^ 3 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 2 + 6 * b ^ 3 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 8 * b ^ 3 * I.sin (e + f * x) ^ 4 + b ^ 3 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 6 * b ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 8 * b ^ 3 * I.sin
      (e + f * x) ^ 2)) / (6 * b * ((k1 : 𝕜) + 2) * a ^ 2 * I.cos (e + f * x) ^ 3 * I.sin
      (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (24 * a ^ 3 * I.sin
      (e + f * x) - 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) - 12 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * b * I.sin (e + f * x) ^ 2 - a * b ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 + 6 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) - 8 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 + 6 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) - 8 * b ^ 3 * I.sin (e + f * x) ^ 2)) / (6 * b *
      ((k1 : 𝕜) + 2) * a ^ 2 * I.cos (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hn7 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn4)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction_holds_real : rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.HoldsForAllExponents .real := rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction_holds_complex : rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.conditions rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.body rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.result rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H1, -, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H8 (by linear_combination I.tan (e + f * x) ^ 3 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : I.sin (e + f * x) ^ 2 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 2 = I.sin (e + f * x) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  refine ⟨⟨H6, hn3⟩, ⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4))
      (pow_ne_zero _ (hn2))⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (H2))) (H4)) (hn3)⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (H2))⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 + I.sin (e + f * x) ^ 2) * (24 * a ^ 2 * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * I.sin (e + f * x) ^ 4 - 24 * a ^ 2 * I.sin
      (e + f * x) ^ 2 - b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 6 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - 8 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 - b ^ 2 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 2 + 6 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 8 * b ^ 2 * I.sin (e + f * x) ^ 4 + b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 6 * b ^ 2 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 8 * b ^ 2 * I.sin
      (e + f * x) ^ 2)) / (24 * a ^ 2 * I.cos (e + f * x) ^ 3 * I.sin (e + f * x) ^ 4 * I.tan
      (e + f * x) ^ 4)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (24 * a ^ 2 * I.cos
      (e + f * x) ^ 2 - 24 * a ^ 2 * I.sin (e + f * x) ^ 2 + b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 6 * b ^ 2 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 8 * b ^ 2 * I.sin
      (e + f * x) ^ 2))) / (24 * a ^ 2 * I.cos (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H7)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction_holds_real : rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.HoldsForAllExponents .real := rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction_holds_complex : rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.conditions rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.body rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.result rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H9 (by linear_combination I.tan (e + f * x) ^ 5 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : I.sin (e + f * x) ^ 4 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 4 = I.sin (e + f * x) ^ 4 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : (k1 : 𝕜) - 2 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination (1 / 2) * h)
  have hn5 : (k1 : 𝕜) ≠ 0 := fun h => H6 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp <;> ring), h, zero_mul])
  have hn6 : b ^ 2 * f * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) * I.sin (e + f * x) ^ 3 ≠ 0 := by
    rw [show b ^ 2 * f * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) * I.sin (e + f * x) ^ 3 =
        (1 / 4) * ((k1 : 𝕜) - 2) * f * (k1 : 𝕜) * b ^ 2 * I.sin (e + f * x) ^ 3 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4))
        (H5)) (hn5)) (pow_ne_zero _ H4)) (pow_ne_zero _ hn2)
  have hn7 : 20 * a ^ 2 * b ^ 2 * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) ≠ 0 := by
    rw [show 20 * a ^ 2 * b ^ 2 * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) = 5 * ((k1 : 𝕜) - 2) *
        (k1 : 𝕜) * a ^ 2 * b ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5))
        (pow_ne_zero _ H3)) (pow_ne_zero _ H4)
  refine ⟨⟨H7, hn3⟩, ⟨⟨⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H5))
      (pow_ne_zero _ (hn2))⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (H3))) (H5)) (hn3)⟩, hp1.1, hn6⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (H4) (H5)) (H6)) (pow_ne_zero _ (hn2))⟩, hn7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 - I.cos (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) + I.sin
      (e + f * x) ^ 2) * (I.cos (e + f * x) ^ 2 * I.tan (e + f * x) ^ 2 + I.cos (e + f * x) * I.sin
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x) ^ 2) * (960 * a ^ 4 * I.cos
      (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 + 960 * a ^ 4 * I.sin
      (e + f * x) ^ 4 - 960 * a ^ 4 * I.sin (e + f * x) ^ 2 + 160 * a ^ 3 * b * I.cos
      (e + f * x) ^ 2 * I.sin (e + f * x) ^ 3 * (k1 : 𝕜) + 160 * a ^ 3 * b * I.sin
      (e + f * x) ^ 5 * (k1 : 𝕜) - 160 * a ^ 3 * b * I.sin (e + f * x) ^ 3 *
      (k1 : 𝕜) - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) ^ 2 + 320 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 320 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) ^ 4 - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 6 *
      (k1 : 𝕜) - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 6 - 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) + 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 + 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 4 - 16 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 3 + 76 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 96 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + b ^ 4 * I.sin (e + f * x) ^ 4 * (k1 : 𝕜) ^ 4 - 16 * b ^ 4 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 3 + 76 * b ^ 4 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) ^ 2 - 96 * b ^ 4 * I.sin (e + f * x) ^ 4 * (k1 : 𝕜) - b ^ 4 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 4 + 16 * b ^ 4 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 3 - 76 * b ^ 4 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 + 96 * b ^ 4 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜)))) / (80 * ((k1 : 𝕜) - 2) * (k1 : 𝕜) * a ^ 2 * b ^ 2 * I.cos
      (e + f * x) ^ 5 * I.sin (e + f * x) ^ 6 * I.tan (e + f * x) ^ 6)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (960 * a ^ 4 * I.sin
      (e + f * x) ^ 2 + 160 * a ^ 3 * b * I.sin (e + f * x) ^ 3 *
      (k1 : 𝕜) + 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 4 *
      (k1 : 𝕜) ^ 2 - 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 4 *
      (k1 : 𝕜) - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 - 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 + 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + b ^ 4 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 4 - 16 * b ^ 4 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 3 + 76 * b ^ 4 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 96 * b ^ 4 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜)))) / (80 * ((k1 : 𝕜) - 2) *
      (k1 : 𝕜) * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 6 * I.tan (e + f * x) ^ 6)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hn8 : (k1 : 𝕜) / 2 + -1 * 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + -1 * 1 = (1 / 2) * ((k1 : 𝕜) - 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn4)
  rw [show (k1 : 𝕜) - 2 = 2 * ((k1 : 𝕜) / 2 + -1 * 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction_holds_real : rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.HoldsForAllExponents .real := rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction_holds_complex : rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
