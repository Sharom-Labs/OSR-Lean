module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Shift powers when the affine factor shares a quadratic root -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Shift the powers without the order tests used to select this recurrence. -/
def rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions : CalculusRule :=
  { rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:7"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions.body rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions.result rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hbal, H4, hn2⟩ := hc
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H4) (hn2)
  refine ⟨hp1.1, ⟨⟨hp1.1, hn3⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination (norm := ring_nf) -X1 * (1+p) * hbal

theorem rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_real :
    rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "a" then -1 else if k = "p" then -4/3 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_complex :
    rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "a" then -1 else if k = "p" then -4/3 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Shift the powers without the order tests used to select this recurrence. -/
def rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions : CalculusRule :=
  { rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:16"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.result rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, H3, H1⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := p + -1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + -1
      * 1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H8⟩, mul_ne_zero (H3) (H1)⟩,
      mul_ne_zero (pow_ne_zero _ (H3)) (H1)⟩, ?_⟩
  have hx1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : n + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_real :
    rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "a" then -1 else if k = "n" then 1/4 else if k = "p" then -4/3 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_complex :
    rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "a" then -1 else if k = "n" then 1/4 else if k = "p" then -4/3 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Shift the powers without the order tests used to select this recurrence. -/
def rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions : CalculusRule :=
  { rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.result rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hbal, ha, he, hn5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + c
      * x ^ 2) (e := p + 1) (r := P.pow (a + c
      * x ^ 2) p * (a + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn4 := mul_ne_zero (mul_ne_zero (show (2 : 𝕜) ≠ 0 by norm_num) ha) hn5
  have hn3 := mul_ne_zero (mul_ne_zero (mul_ne_zero (show (2 : 𝕜) ≠ 0 by norm_num) ha) he) hn5
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H6, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  linear_combination (norm := ring_nf) -2 * x * (1+p) * X1 * X2 * hbal

theorem rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_real :
    rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "a" then -1 else if k = "m" then 4/3 else if k = "p" then -4/3 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_complex :
    rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "a" then -1 else if k = "m" then 4/3 else if k = "p" then -4/3 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Shift the powers without the order tests used to select this recurrence. -/
def rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions : CalculusRule :=
  { rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:19"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.result rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, H5, H1⟩ := hc
  have H3 : d ≠ 0 := by
    intro hd
    have hc0 := L.pow.ne_zero _ _ hF.1
    rw [hd, zero_mul, add_zero] at hc0
    simp [hd, mul_ne_zero H5 (pow_ne_zero 2 hc0)] at hq1
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := p + 1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1 * 1 + -1) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H5) (H1)⟩, H1⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_real :
    rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "a" then -1 else if k = "n" then -1/4 else if k = "p" then 1/3 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_complex :
    rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "a" then -1 else if k = "n" then -1/4 else if k = "p" then 1/3 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
