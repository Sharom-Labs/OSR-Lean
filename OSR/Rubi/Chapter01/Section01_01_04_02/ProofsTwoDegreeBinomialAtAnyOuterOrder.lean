module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_02.StatedRules001To018
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Two-degree binomial recurrence at arbitrary outer order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence uses the displayed divisors and the indicated exponent shift. -/
def rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder : CalculusRule :=
  { rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:18"
    conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
      .ne (.var "n") (.var "j"),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0),
      .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
      .ne (.var "a") (.int 0)] }

private theorem rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x"
      rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder.conditions
      rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder.body
      rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder.result
      rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder, rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨hp0, H1, hq1, Ho2, H4⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have H2 : c ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hsd1 := S.scale (c) (x) _ Ho2 H2 H10
  have hsc1 := L.alg.mul_base _ _ _ Ho2 hsd1 H10
  have hp1 := L.shift (v := c) (e := j + -1 * 1) (r := P.pow c j * c⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1
      * j + 1) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)⁻¹ * (c * x)) 1 (-1) 1 H9 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1
      * j + 1 + -1) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)⁻¹) 1 (-1) 0 H9 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp4 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1
      * j) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)⁻¹) 1 (-1) 0 H9 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  let F := a * P.pow x j + b * P.pow x n
  have hF0 : F ≠ 0 := L.pow.ne_zero _ _ H12
  change P.powDefined F p at H12
  have hp8 := L.shift (v := F) (e := p + 1) (r := P.pow F p * F) 1 1 H12 rfl
    (by push_cast; ring) (by simp)
  have hp9 := L.shift (v := F) (e := p + 1 + -1) (r := P.pow F p) 1 0 H12 rfl
    (by push_cast; ring) (by simp)
  simp only [show a * P.pow x j + b * P.pow x n = F from rfl, hp8.2, hp9.2]
  have hn6 : n + -1 * j ≠ 0 := fun h => H1 (by linear_combination h)
  have hn4 := mul_ne_zero (mul_ne_zero H4 hn6) hp0
  refine ⟨⟨hp6.1, ⟨H10, H11⟩, hp8.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H10, H11⟩, hp8.1⟩, hn4⟩, hsc1.1, hn4⟩, ?_⟩
  have hx1 : P.pow c j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H10)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  subst F
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (c * x) m = X3 at *
  generalize P.pow c j = X4 at *
  generalize P.pow (a * X1 + b * X2) p = X5 at *
  rw [show m = - (j * p + 1) by linear_combination hq1]
  have hjn : -j + n ≠ 0 := fun h => H1 (by linear_combination h)
  field_simp
  ring_nf
  field_simp [hjn]
  ring


theorem rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder_holds_real :
    rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder.HoldsForAllExponents .real := rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder_holds_complex :
    rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReductionAtAnyOuterOrder_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
