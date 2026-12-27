module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules035To036
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction.conditions rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction.body rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction.result rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain rfl : m = 2 * n - 1 := by linear_combination hq1
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n - 1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := I.fn .sinh (a + b * P.pow x n)) (e := p + -1
      * 1) (r := P.pow (I.fn .sinh (a + b * P.pow x n)) p * (I.fn .sinh (a + b
      * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .sinh (a + b
      * P.pow x n)) (e := p + -1) (r := P.pow (I.fn .sinh (a + b * P.pow x n)) p
      * (I.fn .sinh (a + b * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.fn .sinh (a + b * P.pow x n)) (e := p + -1
      * 1 + -1) (r := P.pow (I.fn .sinh (a + b * P.pow x n)) p * (I.fn .sinh (a + b
      * P.pow x n) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := I.fn .sinh (a + b * P.pow x n)) (e := p + -1
      * 2) (r := P.pow (I.fn .sinh (a + b * P.pow x n)) p * (I.fn .sinh (a + b
      * P.pow x n) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : b ^ 2 * n ^ 2 * p ^ 2 ≠ 0 := by
    rw [show b ^ 2 * n ^ 2 * p ^ 2 = b ^ 2 * n ^ 2 * p ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H2) (pow_ne_zero _ H3)) (pow_ne_zero _ hn1)
  have hn3 : b * n * p ≠ 0 := by
    rw [show b * n * p = b * n * p by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) (hn1)
  refine ⟨⟨hp1.1, ⟨H5, L.sinh_defined _⟩, hp6.1⟩, ⟨⟨⟨⟨⟨H5, L.sinh_defined _⟩, H7⟩, hn2⟩, ⟨⟨H5, H5,
      L.cosh_defined _⟩, ⟨H5, L.sinh_defined _⟩, hp3.1⟩, hn3⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .sinh (a + b * P.pow x n)) p * P.pow x n ^ 2
      * (p - 1)) / (p * x * I.fn .sinh (a + b * P.pow x n) ^ 2)) (L.fn.hsq (a + b * P.pow x n)) ?_
  have hx1 : I.fn .sinh (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x n = X1 at *
  generalize I.fn .sinh (a + b * X1) = X2 at *
  generalize P.pow X2 p = X3 at *
  generalize I.fn .cosh (a + b * X1) = X4 at *
  field_simp
  ring

theorem rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction.heads rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction.heads], fun E _ =>
    rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction.heads rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction.heads], fun E _ =>
    rubi06_01_12Rule035XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction.conditions rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction.body rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction.result rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain rfl : m = 2 * n - 1 := by linear_combination hq1
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n - 1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := I.fn .cosh (a + b * P.pow x n)) (e := p + -1
      * 1) (r := P.pow (I.fn .cosh (a + b * P.pow x n)) p * (I.fn .cosh (a + b
      * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .cosh (a + b
      * P.pow x n)) (e := p + -1) (r := P.pow (I.fn .cosh (a + b * P.pow x n)) p
      * (I.fn .cosh (a + b * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.fn .cosh (a + b * P.pow x n)) (e := p + -1
      * 1 + -1) (r := P.pow (I.fn .cosh (a + b * P.pow x n)) p * (I.fn .cosh (a + b
      * P.pow x n) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := I.fn .cosh (a + b * P.pow x n)) (e := p + -1
      * 2) (r := P.pow (I.fn .cosh (a + b * P.pow x n)) p * (I.fn .cosh (a + b
      * P.pow x n) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : b ^ 2 * n ^ 2 * p ^ 2 ≠ 0 := by
    rw [show b ^ 2 * n ^ 2 * p ^ 2 = b ^ 2 * n ^ 2 * p ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H2) (pow_ne_zero _ H3)) (pow_ne_zero _ hn1)
  have hn3 : b * n * p ≠ 0 := by
    rw [show b * n * p = b * n * p by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) (hn1)
  refine ⟨⟨hp1.1, ⟨H5, L.cosh_defined _⟩, hp6.1⟩, ⟨⟨⟨⟨⟨H5, L.cosh_defined _⟩, H7⟩, hn2⟩, ⟨⟨H5, H5,
      L.sinh_defined _⟩, ⟨H5, L.cosh_defined _⟩, hp3.1⟩, hn3⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.fn .cosh (a + b * P.pow x n)) p * P.pow x n ^ 2
      * (p - 1))) / (p * x * I.fn .cosh (a + b * P.pow x n) ^ 2)) (L.fn.hsq (a + b * P.pow x n)) ?_
  have hx1 : I.fn .cosh (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x n = X1 at *
  generalize I.fn .cosh (a + b * X1) = X2 at *
  generalize P.pow X2 p = X3 at *
  generalize I.fn .sinh (a + b * X1) = X4 at *
  field_simp
  ring

theorem rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction.heads rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction.heads], fun E _ =>
    rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction.heads rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction.heads], fun E _ =>
    rubi06_01_12Rule036XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi
