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

/-! # Raise the first and lower the middle order with one linear weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:8"
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:8"
    result := rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction.result
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:9"
    result := rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction.result
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

theorem rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body
        rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.result rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h₀ at *
  obtain ⟨hb, hm, he⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp2 := L.shift (v := a + b * x) (e := m + 1)
    (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H7 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := m + 1 + -1)
    (r := P.pow (a + b * x) m) 1 0 H7 rfl
    (by push_cast; ring) (by simp only [zpow_zero, zpow_one, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn3 := mul_ne_zero (mul_ne_zero hb he) hm
  refine ⟨⟨⟨hp2.1, hp7.1⟩, H9⟩, ⟨⟨⟨⟨hp2.1, H8⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) m = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : b * e + -1 * a * f = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws .real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws .complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws .real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws .complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws .real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws .complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
