module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public noncomputable section

/-! # Linear powers over a quadratic with only the written divisors

The lower shift divides by `b*(n-1)`. The upper shift divides by
`(n+1)*(a*d²+b*c²)`. Source definedness is enough for the shifted
powers, with no tests on the slopes, intercepts, or order.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed rule with only the nonzero denominators retained. -/
def rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReduction with
  id := rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReduction.id ++ "WithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:31"
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "b") (.int 0)] }

private theorem rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.conditions rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.body rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.result rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨Ho1, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1 * 1 + -1) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1 * 2) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : n - 1 ≠ 0 := fun h => Ho1 (by linear_combination h)
  have hn2 : b * (n + -1 * 1) ≠ 0 := by
    rw [show b * (n + -1 * 1) = (n - 1) * b by ring]
    exact mul_ne_zero (hn1) (H4)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨hp1.1, hn2⟩, H4⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : n + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + -1 * 1 = D2 at *
  generalize eD3 : a + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "d" ∨ k = "n" ∨ k = "x" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "d" ∨ k = "n" ∨ k = "x" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_07Rule031LinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- The printed rule with only the nonzero denominators retained. -/
def rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction with
  id := rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction.id ++ "WithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:32"
  conditions := [.ne (.var "n") (.int (-1)),
    .ne (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2)) (.var "a")) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "b"))) (.int 0)] }

private theorem rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.conditions rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.body
        rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.result rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨Ho1, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : n + 1 ≠ 0 := fun h => Ho1 (by linear_combination h)
  have hn2 : a * d ^ 2 + b * c ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn3 : (n + 1) * (b * c ^ 2 + a * d ^ 2) ≠ 0 := by
    rw [show (n + 1) * (b * c ^ 2 + a * d ^ 2) = (n + 1) * (a * d ^ 2 + b * c ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : b * c ^ 2 + a * d ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp1.1, H7⟩, ⟨⟨hp1.1, hn3⟩, hn4⟩, ?_⟩
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : b * c ^ 2 + a * d ^ 2 = D2 at *
  generalize eD3 : a + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "d" ∨ k = "n" ∨ k = "x" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "d" ∨ k = "n" ∨ k = "x" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- The printed rule with only the nonzero denominators retained. -/
def rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction with
  id := rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction.id ++ "WithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:30"
  conditions := [.ne (.var "n") (.int (-1)),
    .ne (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2)) (.var "a")) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "b"))) (.int 0)] }

theorem rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_real

theorem rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_01_02_07Rule032LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_holds_complex

theorem rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "d" ∨ k = "n" ∨ k = "x" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "d" ∨ k = "n" ∨ k = "x" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_07Rule030LinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
