module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.conditions rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.body rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.result rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))) (hn1)
  refine ⟨⟨⟨H9, hr1⟩, H9, hp3.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H10⟩, ⟨H9, hr1⟩,
      hn2⟩, H4⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ =>
      (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((2 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 2 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (-(a * d) / b + d * I.fn .csc
      (e + f * x)) n * b * I.fn .csc (e + f * x)) / I.root (a + b * I.fn .csc (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.conditions rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.body rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.result rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 3 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)) ^ 2) 2 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + 2) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x)) ^ 2) 1 2 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))) (hn1)
  refine ⟨⟨⟨H9, hr1⟩, H9, hp3.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H10⟩, ⟨H9, hr1⟩,
      hn2⟩, pow_ne_zero _ (H4)⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ =>
      (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((4 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 3 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub (((-1) * 4 * P.pow (-(a * d) / b + d * I.fn .csc
      (e + f * x)) n * a * b * I.fn .csc (e + f * x)) / I.root (a + b * I.fn .csc
      (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((4 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
