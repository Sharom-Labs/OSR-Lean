module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Lower the second order by integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Retain only the nonzero factors of the printed denominator. -/
def rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_02Rule019TwoLinearPowersReduction with
    id := "integration.rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:19"
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

/-- Retain only the nonzero factors of the printed denominator. -/
def rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_02Rule025TwoLinearPowersReduction with
    id := "integration.rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:25"
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions.conditions rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions.body rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions.result rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Rule025TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hb, hm⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 := mul_ne_zero hb hm
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H4⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Rule019TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Rule019TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Rule019TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Rule025TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Rule025TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Rule025TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Retain only the nonzero factors of the printed denominator. -/
def rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction with
    id := "integration.rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:10"
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

/-- Retain only the nonzero factors of the printed denominator. -/
def rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction with
    id := "integration.rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:16"
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions.conditions rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions.body rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions.result
        rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hb, hm⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 := mul_ne_zero hb hm
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions_holds_of_laws .complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then 1/3 else if k = "n" then -1/4 else if k = "c" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_02Version4_16Rule016TwoLinearPowersReductionWithDenominatorConditions, rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
