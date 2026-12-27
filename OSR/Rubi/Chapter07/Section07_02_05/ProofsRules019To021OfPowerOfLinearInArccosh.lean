module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.result rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "p" = p,
      env "d2" = d2, env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, ⟨k2, hi1⟩, -, Hg1, -, ⟨k3, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6, H7,
      H8⟩ := hc
  obtain rfl : p = (k2 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k2 H10 (by ring)
  have hz1 : d1 ^ (k2 - 1) = d1 ^ k2
      * d1⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.root_of_pos _ Hg1).2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination d1 * h)
  have hz2 : (c * x + 1) ^ (k2 - 1) = (c * x + 1) ^ k2 * (c
      * x + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (d1 + (c * d1) * x) ^ (k2 - 1) = d1 ^ k2 * d1⁻¹ * ((c * x + 1) ^ k2 * (c
      * x + 1)⁻¹) := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow, hz1, hz2]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * d1⁻¹ * ((c * x + 1) ^ k2 * (c * x + 1)⁻¹))) (k2 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k2 H11 (by ring)
  have hz3 : (-1 : 𝕜) ^ (k2 - 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : d2 ≠ 0 := fun h => H6 (by linear_combination -c * h)
  have hz4 : d2 ^ (k2 - 1) = d2 ^ k2
      * d2⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn3 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination -d2 * h)
  have hz5 : (c * x - 1) ^ (k2 - 1) = (c * x - 1) ^ k2 * (c
      * x - 1)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (d2 + (-(c * d2)) * x) ^ (k2 - 1) = (-1 : 𝕜) ^ k2 * (-1 : 𝕜)⁻¹ * (d2 ^ k2 * d2⁻¹)
      * ((c * x - 1) ^ k2 * (c * x - 1)⁻¹) := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow, hz3,
        hz4, hz5]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * (-1 : 𝕜)⁻¹ * (d2 ^ k2 * d2⁻¹) * ((c * x - 1) ^ k2 * (c * x - 1)⁻¹))) (k2 - 1) H11
      (by push_cast; ring) (by rw [hb2])
  have hn4 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hp5 := L.pow_eq_of_zpow_eq (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := d1 ^ k2
      * (c * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp6 := L.pow_eq_of_zpow_eq (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2) k2 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn5 : I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := by
    rw [show I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2)) * x) 2 = I.root (d2 + (-(c
        * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero hr2 (L.pow.ne_zero _ _ H11))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10)))
  refine ⟨⟨⟨⟨H12, hp4.1⟩, ⟨hr1, hr2⟩, hn5⟩, ⟨hp1.1, hp5.1⟩, hp6.1⟩, ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k2 with hsg | hsg
  · rw [hsg]
    have hq_1 : I.root (d2 + (-(c * d2)) * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + (c * d1) * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hn6 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn7 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn9 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hx3 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        ((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2
            * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d1 + (c * d1) * x) 2 / (d1 * d2
            * I.root (d2 + (-(c * d2)) * x) 2 * (c * x - 1) * (c * x + 1)))
            * hq_1 + (-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c
            * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1) / (d1 * I.root (d2 + (-(c
            * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 * (c * x + 1))) * hq_2
  · rw [hsg]
    have hq_1 : I.root (d2 + (-(c * d2)) * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + (c * d1) * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hn6 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn7 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn9 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hx3 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        (-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2
            * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d1 + (c * d1) * x) 2 / (d1 * d2
            * I.root (d2 + (-(c * d2)) * x) 2 * (c * x - 1) * (c * x + 1))))
            * hq_1 + (-(-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c
            * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1) / (d1 * I.root (d2 + (-(c
            * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 * (c * x + 1)))) * hq_2

theorem rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real := rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.conditions rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.body rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.result rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d1" = d1, env "e1" = e1, env "d2" = d2, env "e2" = e2 at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arccosh (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arccosh (c * x)) n * (a + b * I.fn .arccosh (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arccosh (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arccosh (c * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : d2 ≠ 0 := fun h => H6 (by linear_combination -c * h)
  have hn2 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg2).2)) (hn1)
  have hn3 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : b * c * I.root (-1 * d1 * d2) 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * (n + 1) = b * c * I.root (-1 * d1 * d2) 2
        * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1) hn2)))
        (hn3)
  have hn5 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H8, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp2.1⟩, (Eq.mp (congrArg (I.rootDefined · 2)
      (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1), hn4⟩, (Eq.mp (congrArg
      (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1), hn4⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arccosh hc H8 hn5 rfl, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg2 Ho1 (hc.root _ H8).2.1 (hc.root _ H8).1 ((L.root_ne_zero (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H8).2.1) ((hc.root _ H8).2.2))) ((L.root_ne_zero
              (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H8).1) hn5))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccosh (c * x)) n * (f + g
      * x) ^ k1)) / (I.root (d2 + (-(c * d2)) * x) 2 * I.root (-1 * d1 * d2) 2 * I.root (d1 + (c
      * d1) * x) 2)) hq3 ?_
  have hn8 : c * x - 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn9 : d2 + (-(c * d2)) * x ≠ 0 := by
    rw [show d2 + (-(c * d2)) * x = (-1) * d2 * (c * x - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn8)
  have hx1 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne_zero H11 hn9)
  have hx2 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg2 Ho1).2).1) hn2)
  have hn10 : c * x + 1 ≠ 0 := fun h => (hc.root _ H8).2.2 (by linear_combination h)
  have hn11 : d1 + (c * d1) * x ≠ 0 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring]
    exact mul_ne_zero ((L.root_of_pos _ Hg2).2) (hn10)
  have hx3 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne_zero H10 hn11)
  have hx4 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H8).2.1)
          ((hc.root _ H8).2.2))
  have hx5 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H8).1) hn5)
  have hx6 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn12 : n + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X4 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X5 at *
  generalize I.root (-1 + c * x) 2 = X6 at *
  generalize I.root (1 + c * x) 2 = X7 at *
  generalize I.root (-1 * d1 * d2) 2 = X8 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_real : rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_complex : rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

end

end OSR.Rubi
