module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Raise the first order in a linearly weighted product by determinants -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:10"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:14"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:10"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:11"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:14"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

theorem rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body
        rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.result rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h₀ at *
  obtain ⟨hm, hd, hf⟩ := hc
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b
      * x) (m) * (a + b * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b
      * x) (m)) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn4 := mul_ne_zero (mul_ne_zero hm hd) hf
  refine ⟨⟨⟨hp1.1, H12⟩, H13⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (m) = X3 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
