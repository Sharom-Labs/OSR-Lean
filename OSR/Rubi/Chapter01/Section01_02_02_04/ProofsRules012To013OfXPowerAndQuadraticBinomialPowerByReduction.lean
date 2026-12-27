module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
  id := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, ⟨k3, hi1⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = 2 * (k3 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hz1 : x ^ (2 * k3) = (x ^ k3) ^ 2 := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H7) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k3 : 𝕜)) (r := (x ^ k3) ^ 2) (2
      * k3) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz2 : (-1 : 𝕜) ^ (k3 - 1) = (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : d ^ (k3 - 1) = d ^ k3
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k3) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := 2 * (k3 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ * (d ^ k3 * d⁻¹)) (k3 - 1) (mul_ne_zero (by norm_num) (H2))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow, hz2, hz3])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H6 (by linear_combination h)
  have hn2 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜)) (r := (a * e ^ 2 + c
      * d ^ 2) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz4 : (d + e * x ^ 2) ^ (k2 + 1) = (d + e * x ^ 2) ^ k2 * (d + e
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k2
      * (d + e * x ^ 2)) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (2 * k1 + k3) = e ^ k3
      * (e ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k3) (n := k1) H3 1 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + 2 * (k3 : 𝕜) * 2⁻¹) (r := e ^ k3
      * (e ^ k1) ^ 2) (2 * k1 + k3) (H3)
      (by push_cast; ring) (hz5)
  have hp8 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) = 2 * e ^ k3 * ((k2 : 𝕜) + 1)
        * (e ^ k1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k3 H3))) (hn3))
        (pow_ne_zero _ (zpow_ne_zero k1 H3))
  refine ⟨⟨hp6.1, (L.pow.ne_zero _ _ H8), ⟨⟨hp7.1, hp1.1⟩, hp3.1⟩, hp4.1, hp5.1⟩, ⟨⟨⟨⟨hp4.1,
      hp5.1⟩, hp6.1⟩, hp7.1, hn4⟩, hp7.1, hn4⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : e ^ k3 ≠ 0 := (zpow_ne_zero k3 H3)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx3 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize x ^ k3 = X1 at *
  generalize (d + e * x ^ 2) ^ k2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k3 = X4 at *
  generalize d ^ k3 = X5 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X6 at *
  generalize e ^ k3 = X7 at *
  generalize e ^ k1 = X8 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, ⟨k3, hi1⟩, Ho2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = 2 * (k3 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k3) = (x ^ k3) ^ 2 := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H9) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k3 : 𝕜)) (r := (x ^ k3) ^ 2) (2
      * k3) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + b * x ^ 2 + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz2 : (-1 : 𝕜) ^ (k3 - 1) = (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : d ^ (k3 - 1) = d ^ k3
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k3) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := 2 * (k3 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ * (d ^ k3 * d⁻¹)) (k3 - 1) (mul_ne_zero (by norm_num) (H3))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow, hz2, hz3])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜)) (r := (a
      * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz4 : (d + e * x ^ 2) ^ (k2 + 1) = (d + e * x ^ 2) ^ k2 * (d + e
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k2
      * (d + e * x ^ 2)) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (2 * k1 + k3) = e ^ k3
      * (e ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k3) (n := k1) H4 1 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + 2 * (k3 : 𝕜) * 2⁻¹) (r := e ^ k3
      * (e ^ k1) ^ 2) (2 * k1 + k3) (H4)
      (by push_cast; ring) (hz5)
  have hz6 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H4 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H4)
      (by push_cast; ring) (hz6)
  have hp9 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  have hz7 : (-1 : 𝕜) ^ (1 - k3) = ((-1 : 𝕜) ^ k3)⁻¹
      * (-1 : 𝕜) := zpow_eq_of_exponent_shift (n := k3) (by norm_num) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz8 : d ^ (1 - k3) = (d ^ k3)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k3) H3 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := -1 * (2 * (k3 : 𝕜))
      * 2⁻¹ + 1) (r := ((-1 : 𝕜) ^ k3)⁻¹ * (-1 : 𝕜) * ((d ^ k3)⁻¹
      * d)) (1 - k3) (mul_ne_zero (by norm_num) (H3))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow, hz7, hz8])
  have hz9 : e ^ (-k3) = (e ^ k3)⁻¹ := zpow_eq_of_exponent_shift (n := k3) H4 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := e) (e := -1 * (2 * (k3 : 𝕜)) * 2⁻¹) (r := (e ^ k3)⁻¹) (-k3) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : x ^ (-(2 * k3)) = ((x ^ k3) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H9)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp12 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (2 * (k3 : 𝕜))) (r := ((x ^ k3) ^ 2)⁻¹) (-(2
      * k3)) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz10)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) = 2 * e ^ k3 * ((k2 : 𝕜) + 1)
        * (e ^ k1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k3 H4))) (hn3))
        (pow_ne_zero _ (zpow_ne_zero k1 H4))
  have hn5 : 2 * (e ^ k1) ^ 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * (e ^ k1) ^ 2 * ((k2 : 𝕜) + 1) = 2 * ((k2 : 𝕜) + 1) * (e ^ k1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨⟨hp1.1, hp6.1⟩, (L.pow.ne_zero _ _ H10), ⟨⟨hp10.1, hp8.1⟩, hp3.1⟩, ⟨hp11.1, hp5.1⟩,
      hp12.1⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, hp6.1⟩, hp7.1, hn4⟩, hp4.1, hp8.1, hn5⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k3 ≠ 0 := (zpow_ne_zero k3 (by norm_num))
  have hx2 : d ^ k3 ≠ 0 := (zpow_ne_zero k3 H3)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx4 : e ^ k3 ≠ 0 := (zpow_ne_zero k3 H4)
  have hx5 : x ^ k3 ≠ 0 := (zpow_ne_zero k3 (L.pow.ne_zero _ _ H9))
  have hn6 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx6 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize x ^ k3 = X1 at *
  generalize (d + e * x ^ 2) ^ k2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k3 = X4 at *
  generalize d ^ k3 = X5 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X6 at *
  generalize e ^ k3 = X7 at *
  generalize e ^ k1 = X8 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
