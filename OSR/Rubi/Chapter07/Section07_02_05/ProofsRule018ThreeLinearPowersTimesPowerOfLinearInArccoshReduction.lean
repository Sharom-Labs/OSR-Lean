module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.body rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.result rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "p" = p,
      env "d2" = d2, env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, Ho2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5,
      H6, H7⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H9 (by push_cast; ring)
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination d1 * h)
  have hb1 : (d1 + (c * d1) * x) ^ k2 = d1 ^ k2 * (c * x + 1) ^ k2 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * (c * x + 1) ^ k2)) k2 H9
      (by ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn2 : d2 ≠ 0 := fun h => H5 (by linear_combination -c * h)
  have hn3 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -d2 * h)
  have hb2 : (d2 + (-(c * d2)) * x) ^ k2 = (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2 := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * d2 ^ k2 * (c * x - 1) ^ k2)) k2 H10
      (by ring) (by rw [hb2])
  have hn4 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hz1 : d1 ^ (k2 + 1) = d1 ^ k2
      * d1 := zpow_eq_of_exponent_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : (c * x + 1) ^ (k2 + 1) = (c * x + 1) ^ k2 * (c
      * x + 1) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := d1 ^ k2
      * d1 * ((c * x + 1) ^ k2 * (c * x + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow, hz1, hz2])
  have hz3 : (-1 : 𝕜) ^ (k2 + 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜) := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz4 : d2 ^ (k2 + 1) = d2 ^ k2
      * d2 := zpow_eq_of_exponent_shift (n := k2) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz5 : (c * x - 1) ^ (k2 + 1) = (c * x - 1) ^ k2 * (c
      * x - 1) := zpow_eq_of_exponent_shift (n := k2) hn3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * (-1 : 𝕜) * (d2 ^ k2 * d2) * ((c * x - 1) ^ k2 * (c
      * x - 1))) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow, hz3,
          hz4, hz5])
  have hz6 : (a + I.fn .arccosh (c * x) * b) ^ (k3 + 1) = (a + I.fn .arccosh (c * x) * b) ^ k3
      * (a + I.fn .arccosh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k3) hn4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arccosh (c * x) * b) ^ k3
      * (a + I.fn .arccosh (c * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, hz6])
  have hz7 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz7)
  have hp9 := L.pow_eq_of_zpow_eq (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := d1 ^ k2 * (c * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp10 := L.pow_eq_of_zpow_eq (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  have hp11 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arccosh (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H12))
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hp12 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1
      * (f + g * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz7)
  have hp13 := L.pow_eq_of_zpow_eq (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := d1 ^ k2 * (c * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp14 := L.pow_eq_of_zpow_eq (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2,
    hp13.2, hp14.2]
  have hn5 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg2).2)) (hn2)
  have hn6 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn7 : b * c * I.root (-1 * d1 * d2) 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * ((k3 : 𝕜) + 1) = b * c * I.root (-1 * d1 * d2) 2
        * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H7)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho2).2).1) hn5)))
        (hn6)
  have hn8 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.2.1) H7 (by ring)
  refine ⟨⟨⟨hp12.1, H11, hp7.1⟩, hp13.1, hp14.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp5.1⟩, hp6.1⟩, H11, hp7.1⟩,
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg2 Ho2).2).1), hn7⟩, (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho2).2).1), hn7⟩,
          ⟨fun _ => FunctionHasDerivativeAt.arccosh hc H11 hn8 rfl, fun h => absurd h (by decide)⟩,
          fun h => absurd h (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg2 Ho2 (hc.root _ H11).2.1 (hc.root _ H11).1 ((L.root_ne_zero (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H11).2.1) ((hc.root _ H11).2.2)))
              ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H11).1) hn8))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccosh (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d2 + (-(c
      * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2)) / I.root (-1 * d1 * d2) 2) hq3 ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccosh (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d2 + (-(c
      * d2)) * x) 2 ^ 2)) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2 * I.root (-1 + c
      * x) 2)) hs1 ?_
  have hs2 := L.root_sq _ hr2
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccosh (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1 * d1 * (c
      * x + 1))) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2 * I.root (-1 + c * x) 2)) hs2 ?_
  have hx1 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg2 Ho2).2).1) hn5)
  have hx2 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H11).2.1)
          ((hc.root _ H11).2.2))
  have hx3 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H11).1) hn8)
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn11 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X3 at *
  generalize d1 ^ k2 = X4 at *
  generalize (c * x + 1) ^ k2 = X5 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X6 at *
  generalize (-1 : 𝕜) ^ k2 = X7 at *
  generalize d2 ^ k2 = X8 at *
  generalize (c * x - 1) ^ k2 = X9 at *
  generalize (a + X1 * b) ^ k3 = X10 at *
  generalize I.root (-1 + c * x) 2 = X11 at *
  generalize I.root (1 + c * x) 2 = X12 at *
  generalize I.root (-1 * d1 * d2) 2 = X13 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real := rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex : rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

end

end OSR.Rubi
