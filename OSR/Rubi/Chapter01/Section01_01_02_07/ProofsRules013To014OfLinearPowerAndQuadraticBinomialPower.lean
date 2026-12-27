module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, hq2, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k1 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k1 - 1) H7 (by push_cast; ring)
  have hz1 : b ^ (-k1 - 2) = (b ^ k1)⁻¹
      * (b ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hz2 : (-c + d * x) ^ (-k1 - 2) = ((-c + d * x) ^ k1)⁻¹ * ((-c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : (c + d * x) ^ (-k1 - 2) = ((c + d * x) ^ k1)⁻¹ * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : d ^ (2 * k1 + 4) = (d ^ k1) ^ 2
      * d ^ 4 := zpow_eq_of_exponent_shift (n := k1) H2 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ (-k1 - 2) = (b ^ k1)⁻¹ * (b ^ 2)⁻¹ * (((-c + d
      * x) ^ k1)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k1)⁻¹ * ((c + d * x) ^ 2)⁻¹)
      * ((d ^ k1) ^ 2 * d ^ 4) := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * (-k1 - 2) = 2 * k1 + 4 by ring, hz1, hz2, hz3, hz4]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := ((-1) * 2
      * (k1 : 𝕜) - 3) / 2) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * ((b ^ k1)⁻¹
      * (b ^ 2)⁻¹ * (((-c + d * x) ^ k1)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k1)⁻¹
      * ((c + d * x) ^ 2)⁻¹) * ((d ^ k1) ^ 2 * d ^ 4))) (-k1 - 2) H7
      (by push_cast; ring) (by rw [hb1])
  have hz5 : (-1 : 𝕜) ^ (-k1 - 2) = ((-1 : 𝕜) ^ k1)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz6 : c ^ (-k1 - 2) = (c ^ k1)⁻¹
      * (c ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := -1 * (k1 : 𝕜) + -1 * 2) (r := ((-1 : 𝕜) ^ k1)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ * ((c ^ k1)⁻¹ * (c ^ 2)⁻¹)) (-k1 - 2) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz5, hz6])
  have hz7 : d ^ (2 * k1 + 3) = (d ^ k1) ^ 2
      * d ^ 3 := zpow_eq_of_exponent_shift (n := k1) H2 2 3 (by ring) (by simp only [zpow_ofNat])
  have hp4 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k1 : 𝕜) + 3) (r := (d ^ k1) ^ 2 * d ^ 3) (2
      * k1 + 3) (H2)
      (by push_cast; ring) (hz7)
  have hz8 : (2 : 𝕜) ^ (k1 + 1) = (2 : 𝕜) ^ k1
      * (2 : 𝕜) := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := 2) (e := (k1 : 𝕜) + 1) (r := (2 : 𝕜) ^ k1
      * (2 : 𝕜)) (k1 + 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz8])
  have hz9 : b ^ (k1 + 2) = b ^ k1
      * b ^ 2 := zpow_eq_of_exponent_shift (n := k1) H4 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜) + 2) (r := b ^ k1 * b ^ 2) (k1 + 2) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : d ^ (2 * k1 + 2) = (d ^ k1) ^ 2
      * d ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp7 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k1 : 𝕜) + 2) (r := (d ^ k1) ^ 2 * d ^ 2) (2
      * k1 + 2) (H2)
      (by push_cast; ring) (hz10)
  have hz11 : b ^ (k1 + 1) = b ^ k1
      * b := zpow_eq_of_exponent_shift (n := k1) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜) + 1) (r := b ^ k1 * b) (k1 + 1) (H4)
      (by push_cast; ring) (hz11)
  have hz12 : (2 : 𝕜) ^ (-k1 - 1) = ((2 : 𝕜) ^ k1)⁻¹
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := 2) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((2 : 𝕜) ^ k1)⁻¹
      * (2 : 𝕜)⁻¹) (-k1 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz12])
  have hz13 : (-1 : 𝕜) ^ (-k1 - 1) = ((-1 : 𝕜) ^ k1)⁻¹
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz14 : c ^ (-k1 - 1) = (c ^ k1)⁻¹
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((-1 : 𝕜) ^ k1)⁻¹
      * (-1 : 𝕜)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹)) (-k1 - 1) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz13, hz14])
  have hn3 : -1 * c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz15 : (-c + d * x) ^ (-k1 - 1) = ((-c + d * x) ^ k1)⁻¹ * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := -1 * c + d * x) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((-c + d
      * x) ^ k1)⁻¹ * (-c + d * x)⁻¹) (-k1 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show -1 * c + d * x = (-c + d * x) by ring, hz15])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2]
  have hn5 : (2 : 𝕜) ^ k1 * (2 : 𝕜) * (b ^ k1 * b ^ 2) * (c + d * x) ≠ 0 := by
    rw [show (2 : 𝕜) ^ k1 * (2 : 𝕜) * (b ^ k1 * b ^ 2) * (c + d * x) = 2 * (2 : 𝕜) ^ k1 * b ^ k1
        * b ^ 2 * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k1
        (by norm_num)))) ((zpow_ne_zero k1 H4))) (pow_ne_zero _ H4)) ((L.pow.ne_zero _ _ H6))
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨⟨hp9.1, hp10.1⟩, hp11.1⟩,
      (L.pow.ne_zero _ _ H6)⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, hr1⟩, ⟨hp5.1, hp6.1⟩, hn5⟩, hp7.1, hp8.1,
      mul_ne_zero ((zpow_ne_zero k1 H4)) (H4)⟩, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-((d ^ k1) ^ 2 * d ^ 4 * (2 * (-1 : 𝕜) ^ k1 * (2 : 𝕜) ^ k1 * c ^ k1
      * c - (-c + d * x) ^ k1 * c + (-c + d * x) ^ k1 * d * x))) / (2 * (-1 : 𝕜) ^ k1 * (-c + d
      * x) ^ k1 * (2 : 𝕜) ^ k1 * b ^ k1 * c ^ k1 * c * I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 * b ^ 2 * (-c + d * x) ^ 2 * (c + d * x) ^ 2)) hs1 ?_
  have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : (-c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : (2 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx5 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx6 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx7 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx8 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx9 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn6 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (c + d * x) ^ k1 = X1 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X2 at *
  generalize b ^ k1 = X3 at *
  generalize (-c + d * x) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize (-1 : 𝕜) ^ k1 = X6 at *
  generalize c ^ k1 = X7 at *
  generalize (2 : 𝕜) ^ k1 = X8 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : -c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, -, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ k1 = b ^ k1 * (-c + d * x) ^ k1 * (c + d
      * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹ := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1]
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p * (b ^ k1
      * (-c + d * x) ^ k1 * (c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : -(b * c ^ 2) / d ^ 2 * c⁻¹ + b * x * d⁻¹ ≠ 0 := by
    rw [show -(b * c ^ 2) / d ^ 2 * c⁻¹ + b * x * d⁻¹ = (b * (-c + d
        * x)) / (d ^ 2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H7) (hn2)) (pow_ne_zero _ H4)
  have hp3 := L.pow_eq_of_zpow_eq (v := -(b * c ^ 2) / d ^ 2 * c⁻¹ + b * x
      * d⁻¹) (e := (k1 : 𝕜)) (r := b ^ k1 * (-c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show -(b * c ^ 2) / d ^ 2 * c⁻¹ + b * x * d⁻¹ = b * (-c + d * x)
          * d ^ (-2 : ℤ) by (field_simp), mul_zpow, mul_zpow, ← zpow_mul d,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hn4 : b ^ k1 * (-c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show b ^ k1 * (-c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹ = ((-c + d * x) ^ k1
        * b ^ k1) / ((d ^ k1) ^ 2) by (generalize d ^ k1 = X5 at *; generalize (-c + d * x) ^ k1 = X4 at *; generalize b ^ k1 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero ((zpow_ne_zero k1 hn2)) ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨hp2.1, ⟨⟨H3, H4⟩, hp3.1⟩, hn4⟩, ?_⟩
  have hx2 : (-c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize b ^ k1 = X3 at *
  generalize (-c + d * x) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  field_simp

theorem rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
