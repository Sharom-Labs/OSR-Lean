module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules107To126WithSqrtOfQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.conditions rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.body rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.result rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H6 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H6
      (by push_cast; ring) (by rw [hb1])
  have hz2 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c⁻¹) (k1 - 1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2]
  have hr2 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4 H5
  have hn1 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H8) ((L.root_ne_zero H7 hr2))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  have hn2 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn1⟩, ⟨⟨hr1, H7⟩, hn2⟩, ⟨⟨hp2.1, hp3.1⟩, hp3.1⟩, H8⟩, hp2.1, ?_⟩
  have hx1 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx2 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx3 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hx4 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_real : rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.HoldsForAllExponents .real := rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_complex : rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.conditions rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.body rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.result rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H6 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz2 : (c + d * x) ^ (-k1) = ((c + d
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((c + d * x) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hr2 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4 H5
  have hn1 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H8) ((L.root_ne_zero H7 hr2))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn1⟩, ⟨hp1.1, H7, (L.root_ne_zero H7 hr2)⟩, ⟨hp2.1, hp3.1⟩, H8⟩, hp2.1, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx3 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hx4 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_real : rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.HoldsForAllExponents .real := rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_complex : rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.conditions rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.body rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.result rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.integrals :=
        by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, Ho1, ⟨k2, hi2⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  obtain rfl : m = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H8 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz2 : c ^ (k1 - 2) = c ^ k1
      * (c ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 3 / 2 + -1 * 1 * 2⁻¹) (r := c ^ k1
      * (c ^ 2)⁻¹) (k1 - 2) (H2)
      (by push_cast; ring) (hz2)
  have hp3 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k2 : 𝕜) / 2)
      * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k2 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)
  have hn2 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn1
          (by linear_combination 1 * h)
  have hn3 : a + b * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H9 hn3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  have hn5 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hn7 : (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn8 : e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show e * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn7)
  have hn9 : 2 * e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * e * ((k2 : 𝕜) / 2 + 1) = e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (H1) (hn7)
  refine ⟨⟨⟨hp3.1, ⟨hr1, H9⟩, hn4⟩, ⟨⟨⟨⟨⟨hp5.1, hp2.1⟩, hp5.1⟩, hp2.1⟩, hp6.1⟩, hp6.1⟩, hn5⟩,
      ⟨⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, hr1⟩, H9⟩, hn8⟩, hn9⟩, fun _ => (L.pow.ne_zero _ _ H8), fun _ => hn3⟩,
      ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn3)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn10 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn7)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize P.pow (e * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize I.root (a + b * x ^ 2) 2 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X5 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(b * x ^ 2) + X5 ^ 2) + b * x ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) / 2 + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex

end

end OSR.Rubi
