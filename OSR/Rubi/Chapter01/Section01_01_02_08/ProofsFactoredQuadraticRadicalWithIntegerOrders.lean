module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Factored quadratic radical recurrence at all integer orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A common root cannot be a new pole of the residual on the source domain. -/
private theorem conjugate_factor_ne_zero (L : InterpretationLaws I P) {b c d x p : 𝕜}
    (hd : d ≠ 0) (h : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p) :
    c + -1 * d * x ≠ 0 := by
  intro hz
  apply L.pow.ne_zero _ _ h
  rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 =
    (c + -1 * d * x) * (-(b * (c + d * x) / d ^ 2)) by field_simp; ring, hz, zero_mul]

/-- The proof uses the common root and integer orders, not their signs. -/
def rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors : CalculusRule :=
  { rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction with
    id := "integration.rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:83"
    conditions := [.int (.var "n"), .int (.var "m"),
      .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)),
      .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0)] }

theorem rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.conditions rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.body rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.result rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors, rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, hq1, H1, H2, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (2 : 𝕜) ^ (k1 - 1) = (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := 2) (e := (k1 : 𝕜) + -1 * 1) (r := (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹) (k1 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz1])
  have hz2 : c ^ (k1 + k2 - 2) = c ^ k1 * c ^ k2
      * (c ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 1 (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := c) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 2) (r := c ^ k1 * c ^ k2
      * (c ^ 2)⁻¹) (k1 + k2 - 2) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (k2 - 1) = d ^ k2
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k2) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d) (e := (k2 : 𝕜) + -1 * 1) (r := d ^ k2 * d⁻¹) (k2 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : d ^ (k2 - 2) = d ^ k2
      * (d ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := d) (e := (k2 : 𝕜) + -1 * 2) (r := d ^ k2 * (d ^ 2)⁻¹) (k2 - 2) (H2)
      (by push_cast; ring) (hz4)
  have hz5 : c ^ (k1 + k2 - 1) = c ^ k1 * c ^ k2
      * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c ^ k2
      * c⁻¹) (k1 + k2 - 1) (H1)
      (by push_cast; ring) (hz5)
  have hp9 := L.pow_eq_of_zpow_eq (v := d) (e := (k2 : 𝕜)) (r := d ^ k2) k2 (H2)
      (by ring) (rfl)
  have hz6 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) + -1 * 1) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz6)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H8 ⊢
  have hn4 := conjugate_factor_ne_zero L H2 H7
  have hn5 : b * (d ^ k2 * d⁻¹) * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 ≠ 0 := by
    rw [show b * (d ^ k2 * d⁻¹) * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = (d ^ k2 * b
        * I.root (-(b * c ^ 2) / d ^ 2 + b
        * x ^ 2) 2) / (d) by (generalize d ^ k2 = X7 at *; generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k2 H2)) (H4)) ((L.root_ne_zero hr1
        (L.pow.ne_zero _ _ H7)))) (H2)
  have hn6 : b * (d ^ k2 * (d ^ 2)⁻¹) ≠ 0 := by
    rw [show b * (d ^ k2 * (d ^ 2)⁻¹) = (d ^ k2
        * b) / (d ^ 2) by (generalize d ^ k2 = X7 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero ((zpow_ne_zero k2 H2)) (H4)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨⟨hp4.1, hp8.1⟩, ⟨hp9.1, hp1.1⟩, hp10.1⟩,
      hn4⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, ⟨hp6.1, hr1⟩, hn5⟩, hp7.1, hn6⟩, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      ?_⟩
  have hx1 : d ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx2 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx3 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize x ^ k2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize (2 : 𝕜) ^ k1 = X4 at *
  generalize c ^ k1 = X5 at *
  generalize c ^ k2 = X6 at *
  generalize d ^ k2 = X7 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : c + -1 * d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors_holds_real :
    rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else if k = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.body := by
  norm_num [rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors, rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

theorem rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors_holds_complex :
    rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else if k = "m" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.body := by
  norm_num [rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors, rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

/-- The proof uses the common root and integer orders, not their signs. -/
def rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors : CalculusRule :=
  { rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction with
    id := "integration.rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:84"
    conditions := [.int (.var "n"), .int (.var "m"),
      .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)),
      .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0)] }

theorem rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.conditions rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.body rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.result rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors, rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, hq1, H1, H2, H4⟩ := hc
  have H3 : a ≠ 0 := by
    intro h
    rw [h, zero_mul, add_zero] at hq1
    exact mul_ne_zero H4 (pow_ne_zero _ H1) hq1
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (2 : 𝕜) ^ (k1 - 1) = (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := 2) (e := (k1 : 𝕜) + -1 * 1) (r := (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹) (k1 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz1])
  have hz2 : c ^ (k1 + k2 - 2) = c ^ k1 * c ^ k2
      * (c ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 1 (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := c) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 2) (r := c ^ k1 * c ^ k2
      * (c ^ 2)⁻¹) (k1 + k2 - 2) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (k2 - 1) = d ^ k2
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k2) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d) (e := (k2 : 𝕜) + -1 * 1) (r := d ^ k2 * d⁻¹) (k2 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) + -1 * 1) (r := (c + d * x) ^ k1 * (c + d
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz4)
  have hz5 : c ^ (k1 + k2 - 1) = c ^ k1 * c ^ k2
      * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c ^ k2
      * c⁻¹) (k1 + k2 - 1) (H1)
      (by push_cast; ring) (hz5)
  have hz6 : d ^ (-k2) = (d ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := d) (e := -1 * (k2 : 𝕜)) (r := (d ^ k2)⁻¹) (-k2) (H2)
      (by push_cast; ring) (hz6)
  have hz7 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz7)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H8 ⊢
  have hn4 := conjugate_factor_ne_zero L H2 H7
  have hn5 : b * (d ^ k2 * d⁻¹) * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 ≠ 0 := by
    rw [show b * (d ^ k2 * d⁻¹) * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = (d ^ k2 * b
        * I.root (-(b * c ^ 2) / d ^ 2 + b
        * x ^ 2) 2) / (d) by (generalize d ^ k2 = X7 at *; generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k2 H2)) (H4)) ((L.root_ne_zero hr1
        (L.pow.ne_zero _ _ H7)))) (H2)
  refine ⟨⟨⟨hp1.1, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨hp7.1, ⟨⟨hp4.1, hp8.1⟩, hp9.1⟩,
      hp10.1⟩, hn4⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, ⟨hp6.1, hr1⟩, hn5⟩, H3⟩, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      ?_⟩
  have hx1 : d ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx2 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx3 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx4 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize x ^ k2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize (2 : 𝕜) ^ k1 = X4 at *
  generalize c ^ k1 = X5 at *
  generalize c ^ k2 = X6 at *
  generalize d ^ k2 = X7 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : c + -1 * d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors_holds_real :
    rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else if k = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.body := by
  norm_num [rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors, rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

theorem rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors_holds_complex :
    rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else if k = "m" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors.body := by
  norm_num [rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionWithoutOrderSelectors, rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
