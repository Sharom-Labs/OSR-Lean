module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section

/-! # Weighted trinomial recurrences with compatible scale branches -/

noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale : CalculusRule :=
  { rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction with
    id := "integration.rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:12"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .or (.int (.app2 .mul (.int 2) (.var "n"))) (.gt (.var "d") (.int 0)),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale.conditions rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale.body rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale.result rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale, rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, hs, hn, hp⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hsq : P.pow x (2 * n) = P.pow x n ^ 2 := by
    simpa [mul_comm, zpow_ofNat] using (L.alg.mul_int x n 2 H8).2
  have hsd := S.scale d x (2 * n) hs H2 H9
  obtain ⟨hD, hS⟩ := L.alg.mul_base d x (2 * n) hs hsd H9
  have hD0 := L.alg.ne_zero d (2 * n) hD
  have hp7 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x (2 * n) * x⁻¹) 1 (-1) H9 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d) (e := 2 * n + -1 * 1) (r := P.pow d (2 * n) * d⁻¹) 1 (-1) hD rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := d * x) (e := m + -1 * 2 * n + 1)
    (r := P.pow (d * x) m * (P.pow d (2 * n) * P.pow x (2 * n))⁻¹ * (d * x))
    1 (-1) 1 H7 hsd rfl (by push_cast; ring) (by rw [hS]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := d * x) (e := m + -1 * 2 * n + 1 + -1)
    (r := P.pow (d * x) m * (P.pow d (2 * n) * P.pow x (2 * n))⁻¹)
    1 (-1) 0 H7 hsd rfl (by push_cast; ring) (by rw [hS]; simp only [zpow_neg, zpow_ofNat, pow_one, zpow_zero, pow_zero, mul_one])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := d * x) (e := m + -1 * 2 * n)
    (r := P.pow (d * x) m * (P.pow d (2 * n) * P.pow x (2 * n))⁻¹)
    1 (-1) 0 H7 hsd rfl (by push_cast; ring) (by rw [hS]; simp only [zpow_neg, zpow_ofNat, pow_one, zpow_zero, pow_zero, mul_one])
  simp only [hp3.2, hp4.2, hp6.2, hp7.2, hp8.2, hp9.2, hsq, mul_inv_rev] at H10 ⊢
  generalize hQ : a + b * P.pow x n + c * (P.pow x n) ^ 2 = Q at H10 ⊢
  have hQ0 := L.pow.ne_zero _ _ H10
  have hp11 := L.shift (v := Q) (e := p + 1) (r := P.pow Q p * Q) 1 (1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp12 := L.shift (v := Q) (e := p + 1 + -1) (r := P.pow Q p) 1 0 H10 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp11.2, hp12.2]
  have hn2 : p + 1 ≠ 0 := hp
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : n * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show n * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (p + 1)
        * n * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) hn)
        (hn3)
  refine ⟨⟨⟨hp9.1, H8⟩, ⟨H8, H9⟩, hp11.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, H8⟩, ⟨H8, H9⟩,
      hp11.1⟩, hn4⟩, hD, hn4⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := L.alg.ne_zero x n H8
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : n ≠ 0 := hn
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow d (2 * n) = X3 at *
  generalize P.pow Q p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst Q eD1 eD2
  ring

theorem rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale_holds_real : rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale_holds_of_laws InterpretationLaws.real PositiveScaleLaws.real

theorem rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale_holds_complex : rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale_holds_of_laws InterpretationLaws.complex PositiveScaleLaws.complex)

/-- At x = 1 a positive scale permits monomial order 1/4. -/
example :
    let env : String → ℝ := fun key => if key = "n" then 1/4 else if key = "n2" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale.body := by
  norm_num [rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReductionWithCompatibleScale, rubi01_02_03_02Rule016XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

def rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale : CalculusRule :=
  { rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction with
    id := "integration.rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:15"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.int (.var "n")) (.gt (.var "d") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale.conditions rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale.body rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale.result rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale, rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hs, H3, hm⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hsq : P.pow x (2 * n) = P.pow x n ^ 2 := by
    simpa [mul_comm, zpow_ofNat] using (L.alg.mul_int x n 2 H8).2
  have hsd := S.scale d x n hs H2 H8
  obtain ⟨hD, hS⟩ := L.alg.mul_base d x n hs hsd H8
  have hD0 := L.alg.ne_zero d n hD
  have hp7 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x (2 * n) * x⁻¹) 1 (-1) H9 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  obtain ⟨hXi, hXi_eq⟩ := L.alg.add (d * x) m n H7 hsd
  simp only [hp3.2, hp5.2, hp7.2, hp8.2, hXi_eq, hS, hsq] at H10 ⊢
  generalize hQ : a + b * P.pow x n + c * (P.pow x n) ^ 2 = Q at H10 ⊢
  have hQ0 := L.pow.ne_zero _ _ H10
  have hp10 := L.shift (v := Q) (e := p + 1) (r := P.pow Q p * Q) 1 1 H10 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := Q) (e := p + 1 + -1) (r := P.pow Q p) 1 0 H10 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  have hn2 : m + 1 ≠ 0 := hm
  have hn3 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn2)
  have hn4 : a * P.pow d n * (m + 1) ≠ 0 := by
    rw [show a * P.pow d n * (m + 1) = P.pow d n * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (hD0) (H3)) (hn2)
  refine ⟨⟨⟨hXi, H8⟩, ⟨H8, H9⟩, H10⟩, ⟨⟨⟨hp3.1, ⟨H8, H9⟩, hp10.1⟩, hn3⟩, hD,
      hn4⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow d n = X3 at *
  generalize P.pow Q p = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst Q eD1
  ring

theorem rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale_holds_real : rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale_holds_of_laws InterpretationLaws.real PositiveScaleLaws.real

theorem rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale_holds_complex : rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale_holds_of_laws InterpretationLaws.complex PositiveScaleLaws.complex)

/-- At x = 1 a positive scale permits monomial order 1/4. -/
example :
    let env : String → ℝ := fun key => if key = "n" then 1/4 else if key = "n2" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale.body := by
  norm_num [rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReductionWithCompatibleScale, rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

end OSR.Rubi
