module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedRules001To021
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.2: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.conditions rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.body rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.result rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r at *
  obtain ⟨rfl, rfl, rfl, H1⟩ := hc
  obtain ⟨H2, ⟨⟨⟨H3, H4⟩, H5⟩, H6⟩, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := n + 1) (r := P.pow x n * x) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (n + -1 * 1) * 2⁻¹) (r := P.pow x (3 * (n + -1) * 2⁻¹) * (P.pow x n)⁻¹ * x) 1 (-1) 1 H2 H4
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (n + -1 * 1) * 2⁻¹ + -1) (r := P.pow x (3 * (n + -1) * 2⁻¹) * (P.pow x n)⁻¹) 1 (-1) 0 H2 H4
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow x n * (x ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := x) (e := n + 1 + -1) (r := P.pow x n) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true] at H6 H7 ⊢
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp8 := L.pow_eq_of_half_integer_exponent (v := a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) (e := 3 * 2⁻¹) (r := I.root (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) 2 * (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x))) 1 H6
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp8.2, and_true]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : (b ^ 2 + -1 * 4 * a * c) * I.root (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) 2 ≠ 0 := by
    rw [show (b ^ 2 + -1 * 4 * a * c) * I.root (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) 2 = (-1) * I.root (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) 2 * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))) (hn1)
  refine ⟨⟨⟨hp3.1, ⟨⟨⟨hp4.1, H4⟩, hp2.1⟩, hr1⟩, hn2⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H4)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : I.root (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hn3 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hx4 : a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow x n = X1 at *
  generalize P.pow x (3 * (n + -1) * 2⁻¹) = X2 at *
  generalize I.root (a * (X1 * x⁻¹) + b * X1 + c * (X1 * x)) 2 = X3 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  generalize eD2 : a * (X1 * x⁻¹) + b * X1 + c * (X1 * x) = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_real : rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.HoldsForAllExponents .real := (rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_complex : rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.conditions rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.body rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.result rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r at *
  obtain ⟨rfl, rfl, rfl, H1⟩ := hc
  obtain ⟨H2, ⟨⟨⟨H3, H4⟩, H5⟩, H6⟩, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := n + 1) (r := P.pow x n * x) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (n + -1 * 1) * 2⁻¹) (r := P.pow x ((3 * n + -1) * 2⁻¹) * (P.pow x n)⁻¹) 1 (-1) 0 H2 H4
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (n + -1 * 1) * 2⁻¹ + -1) (r := P.pow x ((3 * n + -1) * 2⁻¹) * (P.pow x n)⁻¹ * x⁻¹) 1 (-1) (-1) H2 H4
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow x n * (x ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := x) (e := n + 1 + -1) (r := P.pow x n) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true] at H6 H7 ⊢
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp8 := L.pow_eq_of_half_integer_exponent (v := a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) (e := 3 * 2⁻¹) (r := I.root (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) 2 * (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x))) 1 H6
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp8.2, and_true]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : (b ^ 2 + -1 * 4 * a * c) * I.root (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) 2 ≠ 0 := by
    rw [show (b ^ 2 + -1 * 4 * a * c) * I.root (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) 2 = (-1) * I.root (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) 2 * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))) (hn1)
  refine ⟨⟨⟨hp3.1, ⟨⟨⟨hp4.1, H4⟩, hp2.1⟩, hr1⟩, hn2⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H4)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : I.root (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hn3 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hx4 : a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow x n = X1 at *
  generalize P.pow x ((3 * n + -1) * 2⁻¹) = X2 at *
  generalize I.root (a * (X1 * x⁻¹) + b * X1 + c * (X1 * x)) 2 = X3 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  generalize eD2 : a * (X1 * x⁻¹) + b * X1 + c * (X1 * x) = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_real : rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.HoldsForAllExponents .real := (rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_complex : rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.body rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.result rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, hq1, H1, H2, H3⟩ := hc
  obtain rfl : m = n - p * q - q - 1 := by linear_combination hq1
  obtain ⟨H4, ⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2) (-1) 2 0 H5 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := q + -1 * n) (r := P.pow x q * (P.pow x n)⁻¹) 1 (-1) 0 H5 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (n - p * q - q - 1) + -1 * n + q + 1) (r := P.pow x (n - p * q - q - 1) * (P.pow x q * (P.pow x n)⁻¹) * x) 1 1 1 H4 hp2.1
      rfl (by push_cast; ring) (by rw [hp2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := n + -1 * q) (r := (P.pow x q * (P.pow x n)⁻¹)⁻¹) (-1) 0 hp2.1 rfl
      (by push_cast; ring) (by rw [hp2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (n - p * q - q - 1) + -1 * n + q + 1 + -1) (r := P.pow x (n - p * q - q - 1) * (P.pow x q * (P.pow x n)⁻¹)) 1 1 0 H4 hp2.1
      rfl (by push_cast; ring) (by rw [hp2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := x) (e := n + -1 * q + -1) (r := (P.pow x q * (P.pow x n)⁻¹)⁻¹ * x⁻¹) (-1) (-1) hp2.1 rfl
      (by push_cast; ring) (by rw [hp2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1) (r := P.pow x n * (P.pow x q * (P.pow x n)⁻¹)⁻¹ * x⁻¹) 1 (-1) (-1) H6 hp2.1
      rfl (by push_cast; ring) (by rw [hp2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp10 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (n - p * q - q - 1) + q) (r := P.pow x q * P.pow x (n - p * q - q - 1)) 1 1 0 H5 H4
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true] at H8 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp12 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp11.2, hp12.2, and_true]
  refine ⟨⟨hp10.1, ⟨⟨H5, H6⟩, hp1.1⟩, hp12.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨⟨H5, H6⟩, hp1.1⟩, H8⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H3)⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hx2 : P.pow x q ≠ 0 := (L.pow_ne H5)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx4 : a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x (n - p * q - q - 1) = X3 at *
  generalize P.pow (a * X1 + b * X2 + c * (X1⁻¹ * X2 ^ 2)) p = X4 at *
  generalize eD1 : a * X1 + b * X2 + c * (X1⁻¹ * X2 ^ 2) = D1 at *
  generalize eD2 : n + -1 * q = D2 at *
  generalize eD3 : 2 * p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.body rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.result rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, H1, hq1, H2, H3, H4⟩ := hc
  obtain rfl : m = (-1) * 2 * n * p - 3 * n + p * q + 3 * q - 1 := by linear_combination hq1
  obtain ⟨H5, ⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2) (-1) 2 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := ((-1) * 2 * n * p - 3 * n + p * q + 3 * q - 1) + -1 * q + 1) (r := P.pow x ((-1) * 2 * n * p - 3 * n + p * q + 3 * q - 1) * (P.pow x q)⁻¹ * x) 1 (-1) 1 H5 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H7 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := ((-1) * 2 * n * p - 3 * n + p * q + 3 * q - 1) + -1 * q + 1 + -1) (r := P.pow x ((-1) * 2 * n * p - 3 * n + p * q + 3 * q - 1) * (P.pow x q)⁻¹) 1 (-1) 0 H5 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q + -1) (r := P.pow x n * (P.pow x q)⁻¹ * x⁻¹) 1 (-1) (-1) H7 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2 * x⁻¹) (-1) 2 (-1) H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := ((-1) * 2 * n * p - 3 * n + p * q + 3 * q - 1) + -1 * q) (r := P.pow x ((-1) * 2 * n * p - 3 * n + p * q + 3 * q - 1) * (P.pow x q)⁻¹) 1 (-1) 0 H5 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, and_true] at H9 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp10.2, hp11.2, and_true]
  have hn1 : -n + q ≠ 0 := fun h => H3 (by linear_combination -1 * h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : a * (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-n + q) * (4 * a * c - b ^ 2) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn2)) (H2)) (H4)
  have hn4 : a * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H2)) (H4)
  refine ⟨⟨hp9.1, ⟨⟨H6, H7⟩, hp1.1⟩, hp10.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, ⟨⟨H6, H7⟩, hp1.1⟩, hp10.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H6)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x ((-1) * 2 * n * p - 3 * n + p * q + 3 * q - 1) = X3 at *
  generalize P.pow (a * X1 + b * X2 + c * (X1⁻¹ * X2 ^ 2)) p = X4 at *
  generalize eD1 : n + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.body rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.result rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, H2, H3⟩ := hc
  obtain ⟨H4, ⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp2 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹ * (x ^ k1) ^ 2) (-1) (2 * k1) H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) (-2) 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹ * x := hz2
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * 2 * (k1 : 𝕜) + q + 1) (r := P.pow x m * P.pow x q * (((x ^ k1) ^ 2)⁻¹ * x)) 1 1 (1 - 2 * k1) H4 H5
      rfl (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹ * x ^ k1) (-1) k1 H5 rfl
      (by push_cast; ring) (by rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz3 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) (-2) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := hz3
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * 2 * (k1 : 𝕜) + q + 1 + -1) (r := P.pow x m * P.pow x q * ((x ^ k1) ^ 2)⁻¹) 1 1 (-(2 * k1)) H4 H5
      rfl (by push_cast; ring) (by rw [hb4] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb5 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz4
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1 * x⁻¹)) (-1) (k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb5] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1 * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 2 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb6 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz5
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb6] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp10 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * 2 * (k1 : 𝕜) + q) (r := P.pow x m * P.pow x q * ((x ^ k1) ^ 2)⁻¹) 1 1 (-(2 * k1)) H4 H5
      rfl (by push_cast; ring) (by rw [hb4] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true] at H8 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp11.2, hp12.2, and_true]
  have hn1 : q - (k1 : 𝕜) ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (q - (k1 : 𝕜)) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) (H3)
  refine ⟨⟨⟨hp10.1, hp4.1⟩, ⟨⟨H5, hp1.1⟩, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨⟨H5, hp1.1⟩, hp2.1⟩, hp11.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H5)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H4))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : (k1 : 𝕜) + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction.body rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction.result rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2) (-1) 2 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q + 1) (r := P.pow x m * (P.pow x q)⁻¹ * x) 1 (-1) 1 H5 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H7 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q + 1 + -1) (r := P.pow x m * (P.pow x q)⁻¹) 1 (-1) 0 H5 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q + -1) (r := P.pow x n * (P.pow x q)⁻¹ * x⁻¹) 1 (-1) (-1) H7 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2 * x⁻¹) (-1) 2 (-1) H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q) (r := P.pow x m * (P.pow x q)⁻¹) 1 (-1) 0 H5 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, and_true] at H9 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp10.2, hp11.2, and_true]
  have hn1 : -n + q ≠ 0 := fun h => H3 (by linear_combination -1 * h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : a * (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-n + q) * (4 * a * c - b ^ 2) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn2)) (H2)) (H4)
  refine ⟨⟨⟨hp9.1, hp3.1⟩, ⟨⟨H6, H7⟩, hp1.1⟩, hp10.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, ⟨⟨H6, H7⟩, hp1.1⟩, hp10.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H6)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : n + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.body rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.result rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, hq1, H1, H2, H3⟩ := hc
  obtain rfl : m = -(p * q) - 2 * q + 2 * (k1 : 𝕜) - 1 := by linear_combination hq1
  obtain ⟨H4, ⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp2 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹ * (x ^ k1) ^ 2) (-1) (2 * k1) H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-2) 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹ * x := hz2
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (-(p * q) - 2 * q + 2 * (k1 : 𝕜) - 1) + -1 * 2 * (k1 : 𝕜) + q + 1) (r := P.pow x q * P.pow x (-(p * q) - 2 * q + 2 * (k1 : 𝕜) - 1) * (((x ^ k1) ^ 2)⁻¹ * x)) 1 1 (1 - 2 * k1) H5 H4
      rfl (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz3 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-2) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := hz3
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (-(p * q) - 2 * q + 2 * (k1 : 𝕜) - 1) + -1 * 2 * (k1 : 𝕜) + q + 1 + -1) (r := P.pow x q * P.pow x (-(p * q) - 2 * q + 2 * (k1 : 𝕜) - 1) * ((x ^ k1) ^ 2)⁻¹) 1 1 (-(2 * k1)) H5 H4
      rfl (by push_cast; ring) (by rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1 * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 2 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz5
  have hp7 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb4] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz6 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb5 : x ^ (-k1) = (x ^ k1)⁻¹ := hz6
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (-(p * q) - 2 * q + 2 * (k1 : 𝕜) - 1) + -1 * (k1 : 𝕜) + q) (r := P.pow x q * P.pow x (-(p * q) - 2 * q + 2 * (k1 : 𝕜) - 1) * (x ^ k1)⁻¹) 1 1 (-k1) H5 H4
      rfl (by push_cast; ring) (by rw [hb5] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, and_true] at H8 ⊢
  have hp9 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp10 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp9.2, hp10.2, and_true]
  refine ⟨⟨hp8.1, ⟨⟨H5, hp1.1⟩, hp2.1⟩, H8⟩, ⟨⟨⟨hp3.1, ⟨⟨H5, hp1.1⟩, hp2.1⟩, hp9.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H5)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x q = X1 at *
  generalize P.pow x (-(p * q) - 2 * q + 2 * (k1 : 𝕜) - 1) = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X1 + b * X3 + c * (X1⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : (k1 : 𝕜) + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction.body rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction.result rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, hq1, H1, H2, H3⟩ := hc
  obtain rfl : m = (-1) * 2 * n * p - 2 * n + p * q + 2 * q - 1 := by linear_combination hq1
  obtain ⟨H4, ⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2) (-1) 2 0 H5 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := ((-1) * 2 * n * p - 2 * n + p * q + 2 * q - 1) + -1 * q + 1) (r := P.pow x ((-1) * 2 * n * p - 2 * n + p * q + 2 * q - 1) * (P.pow x q)⁻¹ * x) 1 (-1) 1 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := ((-1) * 2 * n * p - 2 * n + p * q + 2 * q - 1) + -1 * q + 1 + -1) (r := P.pow x ((-1) * 2 * n * p - 2 * n + p * q + 2 * q - 1) * (P.pow x q)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2 * x⁻¹) (-1) 2 (-1) H5 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := -1 * q + n) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H6 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := ((-1) * 2 * n * p - 2 * n + p * q + 2 * q - 1) + n + -1 * q) (r := P.pow x ((-1) * 2 * n * p - 2 * n + p * q + 2 * q - 1) * (P.pow x n * (P.pow x q)⁻¹)) 1 1 0 H4 hp7.1
      rfl (by push_cast; ring) (by rw [hp7.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, and_true] at H8 ⊢
  have hp9 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp10 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp9.2, hp10.2, and_true]
  refine ⟨⟨hp8.1, ⟨⟨H5, H6⟩, hp1.1⟩, H8⟩, ⟨⟨⟨hp2.1, ⟨⟨H5, H6⟩, hp1.1⟩, hp9.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x ((-1) * 2 * n * p - 2 * n + p * q + 2 * q - 1) = X3 at *
  generalize P.pow (a * X1 + b * X2 + c * (X1⁻¹ * X2 ^ 2)) p = X4 at *
  generalize eD1 : n + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.body rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.result rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H1, H2⟩ := hc
  obtain ⟨H3, ⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H3) 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp2 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹ * (x ^ k1) ^ 2) (-1) (2 * k1) H4 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H3) (-2) 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹ * x := hz2
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * 2 * (k1 : 𝕜) + q + 1) (r := P.pow x m * P.pow x q * (((x ^ k1) ^ 2)⁻¹ * x)) 1 1 (1 - 2 * k1) H3 H4
      rfl (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz3 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H3) (-2) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := hz3
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * 2 * (k1 : 𝕜) + q + 1 + -1) (r := P.pow x m * P.pow x q * ((x ^ k1) ^ 2)⁻¹) 1 1 (-(2 * k1)) H3 H4
      rfl (by push_cast; ring) (by rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H3) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1 * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H3) 2 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz5
  have hp7 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H4 rfl
      (by push_cast; ring) (by rw [hb4] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * 2 * ((k1 : 𝕜) + -1 * q)) (r := P.pow x m * P.pow x q ^ 2 * ((x ^ k1) ^ 2)⁻¹) 1 2 (-(2 * k1)) H3 H4
      rfl (by push_cast; ring) (by rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hb5 : x ^ k1 = x ^ k1 := rfl
  have hp9 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹ * x ^ k1) (-1) k1 H4 rfl
      (by push_cast; ring) (by rw [hb5] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, and_true] at H7 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp10.2, hp11.2, and_true]
  have hn1 : -m + p * q - 2 * p * (k1 : 𝕜) - 1 ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hn2 : c * (m + p * q + 2 * ((k1 : 𝕜) + -1 * q) * p + 1) ≠ 0 := by
    rw [show c * (m + p * q + 2 * ((k1 : 𝕜) + -1 * q) * p + 1) = (-1) * c * (-m + p * q - 2 * p * (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)
  refine ⟨⟨⟨hp8.1, hp9.1⟩, ⟨⟨H4, hp1.1⟩, hp2.1⟩, H7⟩, ⟨⟨⟨hp3.1, ⟨⟨H4, hp1.1⟩, hp2.1⟩, hp10.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H3))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn3 : m + p * q + 2 * ((k1 : 𝕜) + -1 * q) * p + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : m + p * q + 2 * ((k1 : 𝕜) + -1 * q) * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
