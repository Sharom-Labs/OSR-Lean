module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Lower the second order using the sum of the exponents -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Retain only the nonzero factors of the printed denominator. -/
def rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_02Rule028TwoLinearPowersReduction with
    id := "integration.rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:28"
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

/-- Retain only the nonzero factors of the printed denominator. -/
def rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction with
    id := "integration.rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:19"
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

theorem rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions.conditions rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions.body rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions.result rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Rule028TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H2, H1⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Rule028TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Rule028TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule028TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Version4_16Rule019TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
