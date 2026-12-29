module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_01.StatedRules002To010AndVersion4_16Rule001
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # The improper power-sum recurrence at its written divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence requires the written scalar divisor, not any routing tests. -/
def rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor : CalculusRule :=
  { rubi01_02_04_01Rule006PowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.1 (a x^q+b x^n+c x^(2 n-q))^p:6"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .ne (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1)) (.int 0)] }

private theorem rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x"
      rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor.conditions
      rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor.body
      rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor.result
      rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor, rubi01_02_04_01Rule006PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, H2⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := 2 * n + -1 * q + -1) (r := P.pow x (2 * n + -1 * q)
      * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H10 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := p + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) p * (a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1 * q))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * P.pow x (2
      * n + -1 * q)) p * (a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨H9, hp4.1⟩, ⟨⟨H9, H10⟩, H11⟩, hp6.1⟩, ⟨⟨⟨⟨⟨H9, H10⟩, H11⟩, H12⟩, H2⟩, H2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q) ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x (2 * n + -1 * q) = X3 at *
  generalize P.pow (a * X1 + b * X2 + c * X3) p = X4 at *
  generalize eD1 : a * X1 + b * X2 + c * X3 = D1 at *
  generalize eD2 : p * (2 * n + -1 * q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor_holds_real :
    rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor_holds_complex :
    rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor_holds_of_laws InterpretationLaws.complex

/-- Equal monomial orders and an integral outer order are allowed. -/
example :
    let env : String → ℝ := fun k => if k = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor.conditions ∧
      ¬ AllConditionsHold .real .real env rubi01_02_04_01Rule006PowerOfXPowerSumReduction.conditions := by
  norm_num [rubi01_02_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisor, rubi01_02_04_01Rule006PowerOfXPowerSumReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    Expr.closed]

end OSR.Rubi
