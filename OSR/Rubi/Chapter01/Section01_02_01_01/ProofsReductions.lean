module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_01Rule002QuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule002QuadraticPowerClosedForm.conditions rubi01_02_01_01Rule002QuadraticPowerClosedForm.body rubi01_02_01_01Rule002QuadraticPowerClosedForm.result rubi01_02_01_01Rule002QuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_01Rule002QuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Rule002QuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H1)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p * (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : b + 2 * c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) * ((b + 2 * c * x) / (4 * c)) by (field_simp <;> ring), h, zero_mul])
  have hn3 : (2 * p + 1) * (b + 2 * c * x) ≠ 0 := by
    rw [show (2 * p + 1) * (b + 2 * c * x) = (2 * p + 1) * (b + 2 * c * x) by ring]
    exact mul_ne_zero (H2) (hn2)
  refine ⟨⟨hp1.1, hn3⟩, ?_⟩
  have hn4 : b + 2 * c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : 2 * p + 1 = D1 at *
  generalize eD2 : b + 2 * c * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_01Rule002QuadraticPowerClosedForm_holds_real : rubi01_02_01_01Rule002QuadraticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_01Rule002QuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_01Rule002QuadraticPowerClosedForm_holds_complex : rubi01_02_01_01Rule002QuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_01Rule002QuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_01Rule004QuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule004QuadraticPowerRewriting.conditions rubi01_02_01_01Rule004QuadraticPowerRewriting.body rubi01_02_01_01Rule004QuadraticPowerRewriting.result rubi01_02_01_01Rule004QuadraticPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_01Rule004QuadraticPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Rule004QuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨k1, rfl⟩ := hc
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination (b + c * x) * h)
  have hn2 : b + c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination x * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := x ^ k1 * (b + c * x) ^ k1) k1 (L.pow.ne_zero _ _ hF)
      (by push_cast; ring) (by
      rw [show b * x + c * x ^ 2 = x * (b + c * x) by ring, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hn4 : b + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := b + c * x) (e := (k1 : 𝕜)) (r := (b + c * x) ^ k1) k1 (hn4)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  exact ⟨hp2.1, hp3.1⟩

theorem rubi01_02_01_01Rule004QuadraticPowerRewriting_holds_real : rubi01_02_01_01Rule004QuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_01Rule004QuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01Rule004QuadraticPowerRewriting_holds_complex : rubi01_02_01_01Rule004QuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_01Rule004QuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
