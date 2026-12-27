module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction.conditions rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction.body rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction.result rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "a" = a, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨hq1, rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = a * c := by linear_combination -hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := b * x) (e := n + 2 + -1 * 1) (r := P.pow (b * x) (n + 2) * (b * x)⁻¹) 1
      (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .sec (a * x)) (e := n + 1) (r := P.pow (I.fn .sec
      (a * x)) n * I.fn .sec (a * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * x) (e := n + 2 + -1 * 1 + -1) (r := P.pow (b * x) (n + 2) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.fn .sec (a * x)) (e := n + 1 + -1) (r := P.pow (I.fn .sec
      (a * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * x) (e := n + 2 + -1 * 2) (r := P.pow (b * x) (n + 2) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := I.fn .sec (a * x)) (e := n + 2) (r := P.pow (I.fn .sec
      (a * x)) n * I.fn .sec (a * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : a * I.sin (a * x) * x + I.cos (a * x) ≠ 0 := fun h => H10 (by
      linear_combination (c ^ 2 * (a * I.sin (a * x) * x + I.cos (a * x))) * h)
  have hn2 : a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) ≠ 0 := by
    rw [show a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) = a ^ 2 * c ^ 2 *
        (a * I.sin (a * x) * x + I.cos (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ H5)) (hn1)
  refine ⟨⟨hp5.1, H8, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp2.1⟩, hn2⟩, pow_ne_zero _ (H6)⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (b * x) (n + 2) * P.pow (I.fn .sec (a * x)) n * I.fn .sec
      (a * x) * (n + 1))) / (a * x * c ^ 2 * (a * I.sin (a * x) * x + I.cos (a * x))))
      (L.fn.tan_eq_sin_mul_sec (a * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (b * x) (n + 2) * P.pow (I.fn .sec (a * x)) n * I.fn .sec (a * x) *
      (a ^ 2 * x ^ 2 + a * n * I.fn .sec (a * x) * I.sin (a * x) * x + a * I.fn .sec
      (a * x) * I.sin (a * x) * x + I.cos (a * x) * n * I.fn .sec (a * x) + I.cos
      (a * x) * I.fn .sec (a * x))) / (a ^ 2 * c ^ 2 * x ^ 2 * (a * I.sin (a * x) * x + I.cos
      (a * x)) ^ 2)) (L.fn.cos_eq_inv_sec (a * x)) ?_
  have hx1 : I.fn .sec (a * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination b * h)
  have hn4 : c * I.cos (a * x) + (a * c) * x * I.sin (a * x) ≠ 0 := by
    rw [show c * I.cos (a * x) + (a * c) * x * I.sin (a * x) = c * (a * I.sin (a * x) * x + I.cos
        (a * x)) by ring]
    exact mul_ne_zero (H5) (hn1)
  have hn5 : a * I.sin (a * x) * x + I.cos (a * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .sec (a * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize P.pow (b * x) (n + 2) = X3 at *
  generalize I.cos (a * x) = X4 at *
  generalize I.sin (a * x) = X5 at *
  generalize I.tan (a * x) = X6 at *
  generalize eD1 : c * X4 + (a * c) * x * X5 = D1 at *
  generalize eD2 : a * X5 * x + X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction_holds_real : rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction.HoldsForAllExponents .real := rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction_holds_complex : rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule087XPowerTimesSecPowerOverSquareOfSumOfCosAndXReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "p" = p, env "a" = a, env "c" = c, env "e" = e,
      env "f" = f, env "d" = d, env "b" = b, env "m" = m, env "n" = n at *
  have hw0 : c + d * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (c + d * I.sin (e + f * x)) n)
  have key0 : a + b * I.sin (e + f * x) = a * c * I.cos (e + f * x) ^ 2 * (c + d * I.sin
      (e + f * x))⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) * h₁ + I.sin (e + f * x) ^ 2 * h₃ - a * c * L.fn.sq
        (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, ⟨k2, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + (k2 : 𝕜) := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
          generalize I.sin (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), h, zero_mul])
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn2 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (-(a * d) / b + d * I.sin
        (e + f * x))⁻¹ = I.cos (e + f * x) * (a ^ 2 * I.cos (e + f * x) / (a - b * I.sin
        (e + f * x))) by
          generalize I.sin (e + f * x) = X2 at *
          generalize I.cos (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
          h, zero_mul])
  have hz2 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : (a - b * I.sin (e + f * x)) ^ (-k1) = ((a - b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 *
      (-(a * d) / b + d * I.sin (e + f * x))⁻¹) (e := (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos
      (e + f * x) ^ k1) ^ 2 * ((a - b * I.sin (e + f * x)) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (-(a * d) / b + d * I.sin
          (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos (e + f * x) ^ (2 : ℤ) * (a - b * I.sin
          (e + f * x)) ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X2 at *
          generalize I.cos (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            ← zpow_mul a, ← zpow_mul (I.cos (e + f * x)), ← zpow_mul
            (a - b * I.sin (e + f * x)), show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hz4 : (-1 : 𝕜) ^ (k1 + k2) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜) ^ k2 := zpow_eq_of_two_exponent_shift (m := k1) (n :=
      k2) (by norm_num) 1 1 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : d ^ (k1 + k2) = d ^ k1 * d ^ k2 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H8 1 1 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz6 : (a - b * I.sin (e + f * x)) ^ (k1 + k2) = (a - b * I.sin (e + f * x)) ^ k1 *
      (a - b * I.sin (e + f * x)) ^ k2 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) hn1 1 1 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : b ^ (-k1 - k2) = (b ^ k1)⁻¹ * (b ^ k2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H4 (-1)
      (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.sin (e + f * x)) (e := (k1 : 𝕜) + (k2 : 𝕜))
      (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜) ^ k2 * (d ^ k1 * d ^ k2) * ((a - b * I.sin (e + f * x)) ^ k1 *
      (a - b * I.sin (e + f * x)) ^ k2) * ((b ^ k1)⁻¹ * (b ^ k2)⁻¹)) (k1 + k2)
      (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.sin (e + f * x) = (-1 : 𝕜) * d * (a - b * I.sin
          (e + f * x)) * b ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 + k2) = -k1 - k2 by
            ring, hz4, hz5, hz6, hz7])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hz8 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -(a * d) / b) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * a ^ k1 * d ^ k1 *
      (b ^ k1)⁻¹) k1 (H7)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            show (-1 : ℤ) * k1 = -k1 by ring, hz8])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (e + f * x) ^ k1) ^ 2) (2 * k1) (hn2)
      (by push_cast; ring) (hz2)
  have hz9 : b ^ (-k2) = (b ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.sin (e + f * x)) (e := (k1 : 𝕜) +
      (k2 : 𝕜) + -1 * (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (a - b * I.sin (e + f * x)) ^ k2 *
      (b ^ k2)⁻¹) k2 ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.sin (e + f * x) = (-1 : 𝕜) * d * (a - b * I.sin
          (e + f * x)) * b ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k2 = -k2 by ring, hz9])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H10, hp5.1⟩, hp6.1⟩, ⟨hp3.1, hp4.1⟩, ?_⟩
  have hx1 : (a - b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx3 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g + h₀ * x) p = X3 at *
  generalize a ^ k1 = X4 at *
  generalize X1 ^ k1 = X5 at *
  generalize (a - b * X2) ^ k1 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize d ^ k1 = X9 at *
  generalize d ^ k2 = X10 at *
  generalize (a - b * X2) ^ k2 = X11 at *
  generalize b ^ k1 = X12 at *
  generalize b ^ k2 = X13 at *
  field_simp <;> ring

theorem rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
