module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arccos (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arccos (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccos (c * x) * b) ^ (k2 + 1) = (a + I.fn .arccos (c * x) * b) ^ k2
      * (a + I.fn .arccos (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k2 : 𝕜) + 1) (r := (a + I.fn .arccos (c * x) * b) ^ k2 * (a + I.fn .arccos (c
      * x) * b)) (k2 + 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, hz1])
  have hz2 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.fn .arccos (c * x)
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k2 : 𝕜) + 1) = b * c * I.root d 2 * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.2.1) H5 (by ring)
  refine ⟨⟨hp6.1, H8, hp3.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp3.1⟩, (L.root_of_pos _ Hg1).1, hn3⟩,
      (L.root_of_pos _ Hg1).1, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.arccos ic H8 hn4 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H8)))) (by ring)
  refine eq_of_eq_add_mul_sub (-((a + I.fn .arccos (c * x) * b) ^ k2 * (f + g * x) ^ k1)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H8))))
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arccos (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg1).1)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arccos (c * x) * b) ^ k2 * (f + g * x) ^ k1 * (c * x - 1)
      * (c * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H8))) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn8 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k2 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real : rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .real := rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_complex : rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination -(d * (c * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hn3 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hz1 : (-1 : 𝕜) ^ (k2 + 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜) := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : d ^ (k2 + 1) = d ^ k2
      * d := zpow_eq_of_exponent_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz3 : (c * x - 1) ^ (k2 + 1) = (c * x - 1) ^ k2 * (c
      * x - 1) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz4 : (c * x + 1) ^ (k2 + 1) = (c * x + 1) ^ k2 * (c
      * x + 1) := zpow_eq_of_exponent_shift (n := k2) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * (-1 : 𝕜) * (d ^ k2 * d) * ((c * x - 1) ^ k2 * (c * x - 1))
      * ((c * x + 1) ^ k2 * (c * x + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hz5 : (a + I.fn .arcsin (c * x) * b) ^ (k3 + 1) = (a + I.fn .arcsin (c * x) * b) ^ k3
      * (a + I.fn .arcsin (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k3) hn3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arcsin (c * x) * b) ^ k3 * (a + I.fn .arcsin (c
      * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, hz5])
  have hz6 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  have hp7 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsin (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hp9 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  have hp10 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn4 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root d 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k3 : 𝕜) + 1) = b * c * I.root d 2 * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn4)
  have hn6 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.2.1) H6 (by ring)
  refine ⟨⟨⟨hp9.1, H9, hp5.1⟩, hp10.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp4.1⟩, H9, hp5.1⟩, (L.root_of_pos _ Hg2).1,
      hn5⟩, (L.root_of_pos _ Hg2).1, hn5⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H9 hn6 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9))) (by ring)
  refine eq_of_eq_add_mul_sub (-((-1 : 𝕜) ^ k2 * (a + I.fn .arcsin (c * x) * b) ^ k3 * (c * x + 1) ^ k2
      * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H9)))
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arcsin (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg2).1)
  refine eq_of_eq_add_mul_sub (((-1 : 𝕜) ^ k2 * (a + I.fn .arcsin (c * x) * b) ^ k3 * (c * x + 1) ^ k2
      * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1 * (c * x - 1) * (c
      * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9)) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize (c * x - 1) ^ k2 = X6 at *
  generalize (c * x + 1) ^ k2 = X7 at *
  generalize (a + X1 * b) ^ k3 = X8 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X9 at *
  generalize I.root d 2 = X10 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.HoldsForAllExponents .real := rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

end

end OSR.Rubi
