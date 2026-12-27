module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Recurrence at complementary affine and quadratic orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Complementary orders need not be half integers. The recurrence divides by `b` and `n+p+2`. -/
def rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:60"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (-1))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)] }

theorem rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body
        rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.result rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "n" = n, env "c" = c, env "d" = d, env "m" = m, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, hq2, hb, hs⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have he := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H10)).1
  have hd : d ≠ 0 := by
    intro hz
    have h := hq1
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    have hcz : c = 0 := by
      by_contra hc
      exact mul_ne_zero hb (pow_ne_zero _ hc) h
    exact L.pow.ne_zero _ _ H11 (by rw [hz, hcz, zero_mul, add_zero])
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 :=
    (eq_div_iff (pow_ne_zero _ hd)).2 (by linear_combination hq1)
  obtain rfl : m = 1 - p := by linear_combination hq2
  have hp1 := L.shift (v := e * x) (e := n + 1) (r := P.pow (e * x) n * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := (1 - p) + -1 * 2) (r := P.pow (c + d
      * x) (1 - p) * ((c + d * x) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := p + 1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (p) * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := n + 1 + -1) (r := P.pow (e * x) n) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := (1 - p) + -1
      * 2 + -1) (r := P.pow (c + d * x) (1 - p) * ((c + d * x) ^ 3)⁻¹) 1 (-3) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (p)) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x) (e := (1 - p) + -1 * 1) (r := P.pow (c + d
      * x) (1 - p) * (c + d * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn3 := mul_ne_zero (mul_ne_zero hb he) hs
  have hn4 := hs
  refine ⟨⟨⟨H10, hp7.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) (p) = X1 at *
  generalize P.pow (e * x) n = X2 at *
  generalize P.pow (c + d * x) (1 - p) = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then -3 else if k = "m" then -1 else if k = "p" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then -3 else if k = "m" then -1 else if k = "p" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- The original parameter tests allow the recurrence denominator to vanish. -/
example :
    let env : String → ℝ := fun k =>
      if k = "a" then -1 else if k = "p" then -3 else if k = "m" then 4 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body ∧
    ¬ TermIsDefined .real .real env rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result := by
  norm_num [rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨-6, by norm_num⟩

/-- The original parameter tests allow the recurrence denominator to vanish. -/
example :
    let env : String → ℂ := fun k =>
      if k = "a" then -1 else if k = "p" then -3 else if k = "m" then 4 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body ∧
    ¬ TermIsDefined .complex .complex env rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result := by
  norm_num [rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨-6, by norm_num⟩

end OSR.Rubi
