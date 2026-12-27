module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules023To038WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Transfer integer affine orders using the actual recurrence denominator -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence shifts the monomial order by an integer, without requiring it to be integral itself. -/
def rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:96"
    conditions := [.int (.var "n"), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.result rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H3, H5, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hp4 := L.shift 1 (k1 - 1) H8 rfl
    (show m + (k1 : 𝕜) + -1 * 1 = _ by push_cast; ring) (r := P.pow x m * x ^ (k1 - 1)) (by simp)
  have hp5 := L.shift 1 1 H10 rfl (show p + 1 = _ by push_cast; ring) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) (by simp)
  have hp6 := L.shift 1 (k1 - 2) H8 rfl
    (show m + (k1 : 𝕜) + -1 * 1 + -1 = _ by push_cast; ring) (r := P.pow x m * x ^ (k1 - 2)) (by simp)
  have hp7 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  have hz3 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [zpow_one, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H8, H10⟩, ⟨hp2.1, hp3.1, hp8.1⟩, hp3.1, hp9.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, hp5.1⟩,
      mul_ne_zero (H5) (H7)⟩, mul_ne_zero (H5) (H7)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show k1 - 1 = k1 + -1 by ring, show k1 - 2 = k1 + -2 by ring,
    zpow_add₀ hx1, zpow_add₀ hx1]
  simp only [zpow_neg, zpow_one, zpow_ofNat]
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow x m = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize x ^ k1 = X5 at *
  generalize eD1 : m + (k1 : 𝕜) + 2 * p + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then -1 else if k = "n" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

theorem rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then -1 else if k = "n" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

/-- The recurrence shifts the monomial order by an integer, without requiring it to be integral itself. -/
def rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:112"
    conditions := [.int (.var "n"), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.result rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H4, H6, H1⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H8)).1
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz1 : e ^ (k1 - 1) = e ^ k1
      * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (e * x) ^ (k1 - 1) = e ^ k1 * e⁻¹ * (x ^ k1 * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + -1 * 1) (r := P.pow (e * x) m * (e ^ k1
      * e⁻¹ * (x ^ k1 * x⁻¹))) 1 (k1 - 1) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : e ^ (k1 - 2) = e ^ k1
      * (e ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz4 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (e * x) ^ (k1 - 2) = e ^ k1 * (e ^ 2)⁻¹ * (x ^ k1 * (x ^ 2)⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (e * x) m
      * (e ^ k1 * (e ^ 2)⁻¹ * (x ^ k1 * (x ^ 2)⁻¹))) 1 (k1 - 2) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (hn1)
      (by ring) (rfl)
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1 * (x ^ 2)⁻¹) (k1 - 2) (hn1)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H8, H10⟩, ⟨hp1.1, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero (H2)))) (H1)⟩,
      mul_ne_zero (H6) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + (k1 : 𝕜) + 2 * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "n" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

theorem rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "n" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
