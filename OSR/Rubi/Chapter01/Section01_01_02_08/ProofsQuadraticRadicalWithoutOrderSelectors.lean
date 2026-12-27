module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Quadratic radical recurrences without sign selectors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- At a defined quadratic power the other affine factor cannot vanish. -/
private theorem remaining_affine_factor (L : InterpretationLaws I P) {b c d x p : 𝕜}
    (hd : d ≠ 0) (h : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p) :
    -c + d * x ≠ 0 := by
  intro hz
  apply L.pow.ne_zero _ _ h
  rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d * x) / d ^ 2) by
    field_simp; ring, hz, zero_mul]

/-- The same radical recurrence holds for either sign of the two integer orders. -/
def rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors : CalculusRule :=
  { rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:115"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .int (.var "m"), .int (.var "n"),
      .eq (.app2 .add (.var "n") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
      .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0)] }

theorem rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.conditions rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.body rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.result rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors, rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, rfl⟩, hq2, H1, H2, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k2 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k2 - 1) H8 (by push_cast; ring)
  have hz1 : b ^ (-k2 - 2) = (b ^ k2)⁻¹
      * (b ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H4 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 := remaining_affine_factor L H2 H8
  have hz2 : (-c + d * x) ^ (-k2 - 2) = ((-c + d * x) ^ k2)⁻¹ * ((-c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : (c + d * x) ^ (-k2 - 2) = ((c + d * x) ^ k2)⁻¹ * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : d ^ (2 * k2 + 4) = (d ^ k2) ^ 2
      * d ^ 4 := zpow_eq_of_exponent_shift (n := k2) H2 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ (-k2 - 2) = (b ^ k2)⁻¹ * (b ^ 2)⁻¹ * (((-c + d
      * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹ * ((c + d * x) ^ 2)⁻¹)
      * ((d ^ k2) ^ 2 * d ^ 4) := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * (-k2 - 2) = 2 * k2 + 4 by ring, hz1, hz2, hz3, hz4]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := ((-1) * 2
      * (k2 : 𝕜) - 3) / 2) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * ((b ^ k2)⁻¹
      * (b ^ 2)⁻¹ * (((-c + d * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹
      * ((c + d * x) ^ 2)⁻¹) * ((d ^ k2) ^ 2 * d ^ 4))) (-k2 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz5 : (-1 : 𝕜) ^ (k1 - k2 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (by norm_num) 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz6 : c ^ (k1 - k2 - 2) = c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * ((-1 : 𝕜) ^ 2)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹)) (k1 - k2 - 2) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz5, hz6])
  have hz7 : d ^ (-k1 + 2 * k2 + 3) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 3 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H2 (-1) 2 3 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 3) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 3) (-k1 + 2 * k2 + 3) (H2)
      (by push_cast; ring) (hz7)
  have hz8 : (2 : 𝕜) ^ (k2 + 1) = (2 : 𝕜) ^ k2
      * (2 : 𝕜) := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := 2) (e := (k2 : 𝕜) + 1) (r := (2 : 𝕜) ^ k2
      * (2 : 𝕜)) (k2 + 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz8])
  have hz9 : b ^ (k2 + 2) = b ^ k2
      * b ^ 2 := zpow_eq_of_exponent_shift (n := k2) H4 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜) + 2) (r := b ^ k2 * b ^ 2) (k2 + 2) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : d ^ (-k1 + 2 * k2 + 2) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 2 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H2 (-1) 2 2 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 2) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 2) (-k1 + 2 * k2 + 2) (H2)
      (by push_cast; ring) (hz10)
  have hz11 : b ^ (k2 + 1) = b ^ k2
      * b := zpow_eq_of_exponent_shift (n := k2) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜) + 1) (r := b ^ k2 * b) (k2 + 1) (H4)
      (by push_cast; ring) (hz11)
  have hz12 : (2 : 𝕜) ^ (-k2 - 1) = ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := 2) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹) (-k2 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz12])
  have hz13 : (-1 : 𝕜) ^ (k1 - k2 - 1) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (by norm_num) 1 (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz14 : c ^ (k1 - k2 - 1) = c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * (-1 : 𝕜)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹)) (k1 - k2 - 1) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz13, hz14])
  have hp12 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hn3 : -1 * c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz15 : (-c + d * x) ^ (-k2 - 1) = ((-c + d * x) ^ k2)⁻¹ * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp13 := L.pow_eq_of_zpow_eq (v := -1 * c + d * x) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((-c + d
      * x) ^ k2)⁻¹ * (-c + d * x)⁻¹) (-k2 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show -1 * c + d * x = (-c + d * x) by ring, hz15])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2,
    hp13.2]
  have hn5 : (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) ≠ 0 := by
    rw [show (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) = 2 * (2 : 𝕜) ^ k2 * b ^ k2
        * b ^ 2 * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k2
        (by norm_num)))) ((zpow_ne_zero k2 H4))) (pow_ne_zero _ H4)) ((L.pow.ne_zero _ _ H7))
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨hp10.1, hp11.1⟩, ⟨hp12.1, hp1.1⟩,
      hp13.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, ⟨hp6.1, hp7.1⟩, hn5⟩, hp8.1,
      hp9.1, mul_ne_zero ((zpow_ne_zero k2 H4)) (H4)⟩, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-((d ^ k2) ^ 2 * d ^ 4 * (-((-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1
      * c) + (-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1 * d * x + 2 * (-1 : 𝕜) ^ k2
      * (2 : 𝕜) ^ k2 * c ^ k2 * d ^ k1 * x ^ k1 * c))) / (2 * (-1 : 𝕜) ^ k2 * (-c + d * x) ^ k2
      * (2 : 𝕜) ^ k2 * b ^ k2 * c ^ k2 * d ^ k1 * c * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2
      * b ^ 2 * (-c + d * x) ^ 2 * (c + d * x) ^ 2)) hs1 ?_
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (-c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 hn2)
  have hx3 : (2 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx4 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  have hx5 : (c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H7))
  have hx6 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx7 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx8 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx9 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx10 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k1 = X1 at *
  generalize (c + d * x) ^ k2 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize b ^ k2 = X4 at *
  generalize (-c + d * x) ^ k2 = X5 at *
  generalize d ^ k2 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize c ^ k1 = X9 at *
  generalize c ^ k2 = X10 at *
  generalize d ^ k1 = X11 at *
  generalize (2 : 𝕜) ^ k2 = X12 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : -c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors_holds_real :
    rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 1 else if k = "m" then -1 else if k = "p" then (-5/2) else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.body := by
  norm_num [rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors, rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨⟨-1, by norm_num⟩, ⟨1, by norm_num⟩⟩

theorem rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors_holds_complex :
    rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 1 else if k = "m" then -1 else if k = "p" then (-5/2) else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.body := by
  norm_num [rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors, rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨⟨-1, by norm_num⟩, ⟨1, by norm_num⟩⟩

/-- The same radical recurrence holds for either sign of the two integer orders. -/
def rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors : CalculusRule :=
  { rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:116"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .int (.var "m"), .int (.var "n"),
      .eq (.app2 .add (.var "n") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
      .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0)] }

theorem rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.conditions rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.body rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.result rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors, rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, rfl⟩, hq2, H1, H2, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k2 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k2 - 1) H8 (by push_cast; ring)
  have hz1 : b ^ (-k2 - 2) = (b ^ k2)⁻¹
      * (b ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H4 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 := remaining_affine_factor L H2 H8
  have hz2 : (-c + d * x) ^ (-k2 - 2) = ((-c + d * x) ^ k2)⁻¹ * ((-c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : (c + d * x) ^ (-k2 - 2) = ((c + d * x) ^ k2)⁻¹ * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : d ^ (2 * k2 + 4) = (d ^ k2) ^ 2
      * d ^ 4 := zpow_eq_of_exponent_shift (n := k2) H2 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ (-k2 - 2) = (b ^ k2)⁻¹ * (b ^ 2)⁻¹ * (((-c + d
      * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹ * ((c + d * x) ^ 2)⁻¹)
      * ((d ^ k2) ^ 2 * d ^ 4) := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * (-k2 - 2) = 2 * k2 + 4 by ring, hz1, hz2, hz3, hz4]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := ((-1) * 2
      * (k2 : 𝕜) - 3) / 2) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * ((b ^ k2)⁻¹
      * (b ^ 2)⁻¹ * (((-c + d * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹
      * ((c + d * x) ^ 2)⁻¹) * ((d ^ k2) ^ 2 * d ^ 4))) (-k2 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz5 : (-1 : 𝕜) ^ (k1 - k2 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (by norm_num) 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz6 : c ^ (k1 - k2 - 2) = c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * ((-1 : 𝕜) ^ 2)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹)) (k1 - k2 - 2) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz5, hz6])
  have hz7 : d ^ (-k1 + 2 * k2 + 3) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 3 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H2 (-1) 2 3 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 3) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 3) (-k1 + 2 * k2 + 3) (H2)
      (by push_cast; ring) (hz7)
  have hz8 : (2 : 𝕜) ^ (k2 + 1) = (2 : 𝕜) ^ k2
      * (2 : 𝕜) := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := 2) (e := (k2 : 𝕜) + 1) (r := (2 : 𝕜) ^ k2
      * (2 : 𝕜)) (k2 + 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz8])
  have hz9 : b ^ (k2 + 2) = b ^ k2
      * b ^ 2 := zpow_eq_of_exponent_shift (n := k2) H4 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜) + 2) (r := b ^ k2 * b ^ 2) (k2 + 2) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : d ^ (2 * k2 + 2) = (d ^ k2) ^ 2
      * d ^ 2 := zpow_eq_of_exponent_shift (n := k2) H2 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp8 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k2 : 𝕜) + 2) (r := (d ^ k2) ^ 2 * d ^ 2) (2
      * k2 + 2) (H2)
      (by push_cast; ring) (hz10)
  have hz11 : b ^ (k2 + 1) = b ^ k2
      * b := zpow_eq_of_exponent_shift (n := k2) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜) + 1) (r := b ^ k2 * b) (k2 + 1) (H4)
      (by push_cast; ring) (hz11)
  have hz12 : (2 : 𝕜) ^ (-k2 - 1) = ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := 2) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹) (-k2 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz12])
  have hz13 : (-1 : 𝕜) ^ (k1 - k2 - 1) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (by norm_num) 1 (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz14 : c ^ (k1 - k2 - 1) = c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * (-1 : 𝕜)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹)) (k1 - k2 - 1) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz13, hz14])
  have hz15 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp12 := L.pow_eq_of_zpow_eq (v := d) (e := -1 * (k1 : 𝕜)) (r := (d ^ k1)⁻¹) (-k1) (H2)
      (by push_cast; ring) (hz15)
  have hz16 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp13 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k1 : 𝕜)) (r := (x ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz16)
  have hn3 : -1 * c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz17 : (-c + d * x) ^ (-k2 - 1) = ((-c + d * x) ^ k2)⁻¹ * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp14 := L.pow_eq_of_zpow_eq (v := -1 * c + d * x) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((-c + d
      * x) ^ k2)⁻¹ * (-c + d * x)⁻¹) (-k2 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show -1 * c + d * x = (-c + d * x) by ring, hz17])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2,
    hp13.2, hp14.2]
  have hn5 : (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) ≠ 0 := by
    rw [show (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) = 2 * (2 : 𝕜) ^ k2 * b ^ k2
        * b ^ 2 * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k2
        (by norm_num)))) ((zpow_ne_zero k2 H4))) (pow_ne_zero _ H4)) ((L.pow.ne_zero _ _ H7))
  refine ⟨⟨⟨hp1.1, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨⟨⟨hp10.1, hp11.1⟩, hp12.1⟩,
      hp13.1⟩, hp14.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, ⟨hp6.1, hp7.1⟩, hn5⟩,
      hp8.1, hp9.1, mul_ne_zero ((zpow_ne_zero k2 H4)) (H4)⟩, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-((d ^ k2) ^ 2 * d ^ 4 * (-((-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1
      * c) + (-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1 * d * x + 2 * (-1 : 𝕜) ^ k2
      * (2 : 𝕜) ^ k2 * c ^ k2 * d ^ k1 * x ^ k1 * c))) / (2 * (-1 : 𝕜) ^ k2 * (-c + d * x) ^ k2
      * (2 : 𝕜) ^ k2 * b ^ k2 * c ^ k2 * d ^ k1 * c * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2
      * b ^ 2 * (-c + d * x) ^ 2 * (c + d * x) ^ 2)) hs1 ?_
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (-c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 hn2)
  have hx3 : (2 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx4 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  have hx5 : (c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H7))
  have hx6 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx7 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx8 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx9 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx10 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx11 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k1 = X1 at *
  generalize (c + d * x) ^ k2 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize b ^ k2 = X4 at *
  generalize (-c + d * x) ^ k2 = X5 at *
  generalize d ^ k2 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize c ^ k1 = X9 at *
  generalize c ^ k2 = X10 at *
  generalize d ^ k1 = X11 at *
  generalize (2 : 𝕜) ^ k2 = X12 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : -c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors_holds_real :
    rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 1 else if k = "m" then 1 else if k = "p" then (-5/2) else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.body := by
  norm_num [rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors, rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors_holds_complex :
    rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 1 else if k = "m" then 1 else if k = "p" then (-5/2) else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors.body := by
  norm_num [rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithoutSignSelectors, rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
