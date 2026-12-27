module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules001To046
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.body rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.result rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := I.sin (d + e * x)) (e := 2 * n) (r := P.pow (I.sin
      (d + e * x)) n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H10 ⊢
  have hn2 : 2 * P.pow (I.sin (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin
        (d + e * x)) n ^ 2 = (2 * P.pow (I.sin (d + e * x)) n * c + b) * ((2 * P.pow (I.sin
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.sin (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.sin (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.sin
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow
      (I.sin (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.sin
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin
          (d + e * x)) n ^ 2 = (2 * P.pow (I.sin (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.sin (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.sin (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := b + 2 * c * P.pow (I.sin (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.sin (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.sin (d + e * x)) n = (2 * P.pow (I.sin
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨H7, H8, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting_holds_real : rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .real := rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.body rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.result rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := I.cos (d + e * x)) (e := 2 * n) (r := P.pow (I.cos
      (d + e * x)) n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H10 ⊢
  have hn2 : 2 * P.pow (I.cos (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
        (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) * ((2 * P.pow (I.cos
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow
      (I.cos (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
          (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.cos (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := b + 2 * c * P.pow (I.cos (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.cos (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.cos (d + e * x)) n = (2 * P.pow (I.cos
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨H7, H8, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting_holds_real : rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .real := rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
