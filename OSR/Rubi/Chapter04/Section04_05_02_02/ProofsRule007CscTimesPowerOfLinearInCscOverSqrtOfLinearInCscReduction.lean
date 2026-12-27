module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.conditions rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.body rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.result
        rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨⟨H6, H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hn2 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜)) (r :=
      (-1 : 𝕜) ^ k1 * d ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * (b ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 1) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : b ^ (1 - k1) = (b ^ k1)⁻¹ * b := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 1 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + -1 * 1)
      (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹) * ((b ^ k1)⁻¹ * b)) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz2, hz3, hz4, hz5])
  have hz6 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : d ^ (k1 - 2) = d ^ k1 * (d ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz8 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 2) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz9 : b ^ (2 - k1) = (b ^ k1)⁻¹ * b ^ 2 := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 2 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e :=
      (k1 : 𝕜) + -1 * 1 + -1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹) *
      ((a - b * I.fn .csc (e + f * x)) ^ k1 * ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹) *
      ((b ^ k1)⁻¹ * b ^ 2)) (k1 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 2) = 2 - k1 by ring, hz6, hz7, hz8, hz9])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn3 : 2 * (k1 : 𝕜) - 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 - 1 ≠ 0)
  have hn4 : f * (2 * (k1 : 𝕜) + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * (k1 : 𝕜) + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H11)) (hn3)
  have hn5 : 2 * (k1 : 𝕜) + -1 * 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H9, H9, hp2.1⟩, ⟨H9, H10⟩, H11⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H9, hp2.1⟩,
      ⟨H9, H10⟩, hn4⟩, hn5⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * b *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) + b ^ 2 * I.fn .csc
      (e + f * x) ^ 2))) / (b ^ k1 * I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 *
      (k1 : 𝕜) - 1) * (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  refine eq_of_eq_add_mul_sub (((-1 : 𝕜) ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * I.fn .csc
      (e + f * x) * (2 * a * (k1 : 𝕜) - a + 2 * b * I.fn .csc (e + f * x) *
      (k1 : 𝕜) - 3 * b * I.fn .csc (e + f * x))) / (b ^ k1 * I.root (a + b * I.fn .csc
      (e + f * x)) 2 * (2 * (k1 : 𝕜) - 1) * (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc
      (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hn6 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn2 (by linear_combination h)
  rw [show 2 * (k1 : 𝕜) - 1 = 2 * (k1 : 𝕜) + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize (-1 : 𝕜) ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (a - b * X1) ^ k1 = X4 at *
  generalize b ^ k1 = X5 at *
  generalize I.root (a + b * X1) 2 = X6 at *
  generalize I.fn .cot (e + f * x) = X7 at *
  generalize eD1 : a - b * X1 = D1 at *
  generalize eD2 : 2 * (k1 : 𝕜) + -1 * 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction_holds_real : rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction_holds_complex : rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
