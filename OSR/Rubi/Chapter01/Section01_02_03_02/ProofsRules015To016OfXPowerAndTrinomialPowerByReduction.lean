module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

/-! Rules whose substitution is `y = x ^ n`. -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction.conditions rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction.body rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction.result rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, Ho2, Ho3, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (d * x) ^ (1 - k1) = (d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x) := by
    rw [show d * x = d * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz5 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d * x) ^ (-k1) = (d ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz5, hz6]
  have hp6 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz7 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz7)
  have hz8 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz8)
  have hp9 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d * x) m * ((d ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp10 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz9 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 + 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz9])
  have hp12 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  simp only [hp10.2, hp11.2, hp12.2]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : (k1 : 𝕜) * ((k2 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (k1 : 𝕜) * ((k2 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * ((k2 : 𝕜) + 1)
        * (k1 : 𝕜) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.root_of_pos _ Hg1).2))
        (hn3)
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩,
      hp11.1⟩, hn4⟩, hp5.1, hn4⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction_holds_real : rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction_holds_complex : rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_02Rule015XPowerTimesTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction.conditions rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction.body rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction.result rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, Ho2, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (2 * k1 - 1) = (d ^ k1) ^ 2
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := (d ^ k1) ^ 2 * d⁻¹) (2
      * k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (1 - 2 * k1) = ((d ^ k1) ^ 2)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-2) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (d * x) ^ (1 - 2 * k1) = ((d ^ k1) ^ 2)⁻¹ * d * (((x ^ k1) ^ 2)⁻¹ * x) := by
    rw [show d * x = d * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * d * (((x ^ k1) ^ 2)⁻¹ * x))) 1 (1 - 2 * k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz5 : d ^ (2 * k1) = (d ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k1 : 𝕜)) (r := (d ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz5)
  have hz6 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz7 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb2 : (d * x) ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz6, hz7]
  have hp6 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1 + -1) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz8 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz9)
  have hp9 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp10 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz10 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 + 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz10])
  have hp12 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  simp only [hp10.2, hp11.2, hp12.2]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : (k1 : 𝕜) * ((k2 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (k1 : 𝕜) * ((k2 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * ((k2 : 𝕜) + 1)
        * (k1 : 𝕜) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.root_of_pos _ Hg1).2))
        (hn3)
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩,
      hp11.1⟩, hn4⟩, hp5.1, hn4⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction_holds_real : rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction_holds_complex : rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
