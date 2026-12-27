module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.ReductionFormula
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

theorem rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.conditions rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.body rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.result rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, Ho1, H1, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := -n + (k1 : 𝕜) - 1 + -1) (r :=
      P.pow (a + b * I.fn .csc (e + f * x)) (-n + (k1 : 𝕜) - 1) * (a + b * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := -n + (k1 : 𝕜) - 1 + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) (-n + (k1 : 𝕜) - 1) * (a + b * I.fn .csc
      (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H12, H12, hp3.1⟩, H12, H13⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H9)), H12, H11⟩, H12,
      H13⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H1)⟩, mul_ne_zero (H3) (H1)⟩,
      ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H9)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * P.pow
      (a + b * I.fn .csc (e + f * x)) (-n + (k1 : 𝕜) - 1) * b * (a ^ 2 - 2 * a * b * I.fn .csc
      (e + f * x) * n + a * b * I.fn .csc (e + f * x) * (k1 : 𝕜) - a * b * I.fn .csc
      (e + f * x) - b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜))) / (a * (2 * n - 2 *
      (k1 : 𝕜) + 1) * (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H9)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * P.pow
      (a + b * I.fn .csc (e + f * x)) (-n + (k1 : 𝕜) - 1) * I.fn .csc (e + f * x) *
      (2 * a * n - a * (k1 : 𝕜) + a + b * I.fn .csc (e + f * x) * (k1 : 𝕜) - b * I.fn .csc
      (e + f * x)))) / (a * (2 * n - 2 * (k1 : 𝕜) + 1) * (a - b * I.fn .csc (e + f * x)) *
      (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  rw [show 2 * n - 2 * (k1 : 𝕜) + 1 = -1 * (2 * (-n + (k1 : 𝕜) - 1) + 1) by ring]
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n + (k1 : 𝕜) - 1) = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : 2 * (-n + (k1 : 𝕜) - 1) + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction_holds_real : rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction_holds_complex : rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.conditions rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.body rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.result rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H12 (by push_cast; ring)
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (-(a * d) / b + d * I.fn .csc (e + f * x)) ^ k1 = (-1 : 𝕜) ^ k1 * d ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * (b ^ k1)⁻¹ := by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
        (e + f * x)) * b ^ (-1 : ℤ) by
        (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
          mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k1 = -k1 by ring, hz1]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + 1 / 2)
      (r := I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 * ((-1 : 𝕜) ^ k1 * d ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * (b ^ k1)⁻¹)) k1 H12
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 1) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : b ^ (1 - k1) = (b ^ k1)⁻¹ * b := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 1 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (-(a * d) / b + d * I.fn .csc (e + f * x)) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ *
      (d ^ k1 * d⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 * (a - b * I.fn .csc (e + f * x))⁻¹) *
      ((b ^ k1)⁻¹ * b) := by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
        (e + f * x)) * b ^ (-1 : ℤ) by
        (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
          mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz2, hz3, hz4, hz5]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e :=
      (k1 : 𝕜) + 1 / 2 + -1 * 1) (r := I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 *
      ((-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹) * ((b ^ k1)⁻¹ * b))) (k1 - 1) (L.root_pow _ _ hr1
      (L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz6 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : d ^ (k1 - 2) = d ^ k1 * (d ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz8 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 2) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz9 : b ^ (2 - k1) = (b ^ k1)⁻¹ * b ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 2 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (-(a * d) / b + d * I.fn .csc (e + f * x)) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 *
      ((-1 : 𝕜) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 *
      ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹) * ((b ^ k1)⁻¹ * b ^ 2) := by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
        (e + f * x)) * b ^ (-1 : ℤ) by
        (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
          mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 2) = 2 - k1 by ring, hz6, hz7, hz8, hz9]
  have hp4 := L.pow_eq_of_half_integer_exponent (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e :=
      (k1 : 𝕜) + 1 / 2 + -1 * 1 + -1) (r := I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 *
      ((-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹) * ((a - b * I.fn .csc
      (e + f * x)) ^ k1 * ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹) * ((b ^ k1)⁻¹ * b ^ 2)))
      (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
          rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : 2 * m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * f * (2 * m + 1) ≠ 0 := by
    rw [show b * f * (2 * m + 1) = b * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H1)) (hn2)
  have hn4 : b * (2 * m + 1) ≠ 0 := by
    rw [show b * (2 * m + 1) = b * (2 * m + 1) by ring]
    exact mul_ne_zero (H3) (hn2)
  refine ⟨⟨⟨H11, H11, hp5.1⟩, H11, hp2.1⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H8)), H11, H10⟩, H11,
      hp2.1⟩, hn3⟩, hn4⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H8)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * (-1 : 𝕜) ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * a ^ 2 * I.root (-(a * d) / b + d * I.fn .csc
      (e + f * x)) 2 * (2 * a ^ 2 + 2 * a * b * I.fn .csc (e + f * x) * m - 2 * a * b * I.fn .csc
      (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc (e + f * x) - 2 * b ^ 2 * I.fn .csc
      (e + f * x) ^ 2 * m - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2))) / (b ^ k1 * b * (2 * m + 1) * (a + b * I.fn .csc (e + f * x)) *
      (a - b * I.fn .csc (e + f * x)) ^ 2)) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H8)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * (-1 : 𝕜) ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * I.fn .csc (e + f * x) ^ 2 * I.root
      (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 * (2 * a ^ 2 + 2 * a * b * I.fn .csc
      (e + f * x) * m - 2 * a * b * I.fn .csc (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * m - 2 * b ^ 2 * I.fn .csc
      (e + f * x) ^ 2 * (k1 : 𝕜) - b ^ 2 * I.fn .csc (e + f * x) ^ 2))) / (b ^ k1 * b *
      (2 * m + 1) * (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : 2 * m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.root (-(a * d) / b + d * X1) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize (a - b * X1) ^ k1 = X6 at *
  generalize b ^ k1 = X7 at *
  generalize I.fn .cot (e + f * x) = X8 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : a - b * X1 = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction_holds_real : rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction_holds_complex : rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
