module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H5 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp), h, zero_mul])
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * (-(a2 * b1) / b2) * a2 * c * ((k1 : 𝕜) / 2) * (p + 1) ≠ 0 := by
    rw [show 2 * (-(a2 * b1) / b2) * a2 * c * ((k1 : 𝕜) / 2) * (p + 1) = ((-1) * b1 * c
        * (k1 : 𝕜) * (p + 1) * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (H4)) (H1)) (hn1)) (hn2)) (pow_ne_zero _ H6)) (H7)
  have hn4 : 2 * (-(a2 * b1) / b2) * a2 * ((k1 : 𝕜) / 2) * (p + 1) ≠ 0 := by
    rw [show 2 * (-(a2 * b1) / b2) * a2 * ((k1 : 𝕜) / 2) * (p + 1) = ((-1) * b1 * (k1 : 𝕜)
        * (p + 1) * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4))
        (hn1)) (hn2)) (pow_ne_zero _ H6)) (H7)
  refine ⟨⟨⟨H8, H9, hp4.1⟩, H9, hp5.1⟩, ⟨⟨⟨⟨hp1.1, H9, hp4.1⟩, H9, hp5.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.conditions rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.body rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.result rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (c * x) m * ((c ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H9 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  refine ⟨⟨hp7.1, hp1.1, H9⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, mul_ne_zero (H5) (H1)⟩, hp4.1,
      mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (c * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : m + (k1 : 𝕜) * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H9)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2) + -1 * 1) (r := c ^ k1
      * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp2 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2) + 1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp4 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2) + 1 + -1) (r := P.pow (c
      * x) m * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  refine ⟨⟨⟨hp6.1, H11, H12⟩, H11, H14⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H11, hp7.1⟩, H11, hp8.1⟩,
      mul_ne_zero (mul_ne_zero (H5) (H9)) (H1)⟩, hp3.1, mul_ne_zero (mul_ne_zero (H5) (H9)) (H1)⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c
      * x) m) / x ^ k1) (pow_fraction_pow_denominator L H11 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : m + 2 * ((k1 : 𝕜) / 2) * p + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
