module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_02.StatedRules001To018
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.2: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm.conditions rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm.body rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm.result rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨H1, hq1, Ho1, H2, H3⟩ := hc
  obtain rfl : m = j - n * p - n - 1 := by linear_combination hq1
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination x * h)
  have hsd1 := S.scale (c) (x) _ Ho1 hn1 H5
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H5
  have hp1 := L.shift (v := c) (e := j + -1 * 1) (r := P.pow c j * c⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := (j - n * p - n - 1) + -1 * j + 1) (r := P.pow (c * x) (j - n * p - n - 1) * (P.pow c j * P.pow x j)⁻¹ * (c * x)) 1 (-1) 1 H4 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := (j - n * p - n - 1) + -1 * j + 1 + -1) (r := P.pow (c * x) (j - n * p - n - 1) * (P.pow c j * P.pow x j)⁻¹) 1 (-1) 0 H4 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * P.pow x n) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp6.2, hp7.2, and_true]
  have hn3 : j - n ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn4 : a * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) = (-1) * (j - n) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (H2)) (H3)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H5, H6⟩, hp6.1⟩, hn4⟩, ?_⟩
  have hx1 : P.pow c j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H5)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn5 : n + -1 * j ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (c * x) (j - n * p - n - 1) = X3 at *
  generalize P.pow c j = X4 at *
  generalize P.pow (a * X1 + b * X2) p = X5 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm_holds_real : rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm.HoldsForAllExponents .real := (rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm_holds_of_laws InterpretationLaws.real .real).antiderivative_holds_of_no_integrals

theorem rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm_holds_complex : rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm_holds_of_laws InterpretationLaws.complex .complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi
