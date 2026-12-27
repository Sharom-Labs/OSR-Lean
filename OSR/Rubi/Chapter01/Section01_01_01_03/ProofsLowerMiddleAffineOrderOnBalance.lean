module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Lower the middle order on the combined-order balance -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep only the hypotheses used by the recurrence and its denominators. -/
def rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance : CalculusRule :=
  { rubi01_01_01_03Rule024ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:24"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

theorem rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.conditions rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.body
        rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.result rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance, rubi01_01_01_03Rule024ThreeLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, H1, H7⟩ := hc
  obtain rfl : m = -n - p - 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - p - 2) + 1) (r := P.pow (a + b
      * x) (-n - p - 2) * (a + b * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (-n - p - 2) + 1 + -1) (r := P.pow (a + b
      * x) (-n - p - 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * f - b * e ≠ 0 := fun h => H7 (by linear_combination -h)
  have hn2 : n + p + 1 ≠ 0 := fun h => H1 (by linear_combination -h)
  have hn3 : ((-n - p - 2) + 1) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show ((-n - p - 2) + 1) * (b * e + -1 * a * f) = (a * f - b * e) * (n + p + 1) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨hp1.1, hp6.1⟩, H10⟩, ⟨⟨⟨⟨hp1.1, H9⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : (-n - p - 2) + 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : b * e + -1 * a * f ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p - 2) = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : (-n - p - 2) + 1 = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance_holds_real : rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "c" then 2 else if k = "e" then 3 else if k ∈ ["a", "b", "d", "f"] then 1 else if k = "m" then -7/4 else if k = "n" then -1/4 else 0
    AllConditionsHold .real .real env rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.conditions ∧ TermIsDefined .real .real env rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.body := by
  norm_num [rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance, rubi01_01_01_03Rule024ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance_holds_off_all_cuts : rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.HoldsOffAllCuts .complex :=
  rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance_holds_complex : rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance_holds_off_all_cuts

example :
    let env : String → ℂ := fun k =>
      if k = "c" then 2 else if k = "e" then 3 else if k ∈ ["a", "b", "d", "f"] then 1 else if k = "m" then -7/4 else if k = "n" then -1/4 else 0
    AllConditionsHold .complex .complex env rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.conditions ∧ TermIsDefined .complex .complex env rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance.body := by
  norm_num [rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance, rubi01_01_01_03Rule024ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Keep only the hypotheses used by the recurrence and its denominators. -/
def rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:21"
    result := rubi01_01_01_03Rule024ThreeLinearPowersReduction.result
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance_holds_real : rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance_holds_real

example :
    let env : String → ℝ := fun k =>
      if k = "c" then 2 else if k = "e" then 3 else if k ∈ ["a", "b", "d", "f"] then 1 else if k = "m" then -7/4 else if k = "n" then -1/4 else 0
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance.conditions ∧ TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance.body := by
  norm_num [rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance_holds_complex : rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule024ThreeLinearPowersReductionOnBalance_holds_off_all_cuts

example :
    let env : String → ℂ := fun k =>
      if k = "c" then 2 else if k = "e" then 3 else if k ∈ ["a", "b", "d", "f"] then 1 else if k = "m" then -7/4 else if k = "n" then -1/4 else 0
    AllConditionsHold .complex .complex env rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance.conditions ∧ TermIsDefined .complex .complex env rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance.body := by
  norm_num [rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionOnBalance, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
