module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Paired binomial recurrences shifting the outer order -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction with
    id := "integration.rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:20"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)] }

private theorem rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.result rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, H1⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n
      * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a1 + b1
      * P.pow x n) (e := p + -1) (r := P.pow (a1 + b1
      * P.pow x n) p * (a1 + b1
      * P.pow x n)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a2 + b2 * P.pow x n) (e := p + -1) (r := P.pow (a2 + b2
      * P.pow x n) p * (a2 + b2 * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a1 + b1 * P.pow x n) (e := p + -1
      * 1) (r := P.pow (a1 + b1 * P.pow x n) p * (a1 + b1
      * P.pow x n)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x n) (e := p + -1
      * 1) (r := P.pow (a2 + b2 * P.pow x n) p * (a2 + b2
      * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  refine ⟨⟨⟨H9, H10, hp6.1⟩, H10, hp7.1⟩, ⟨⟨⟨⟨hp1.1, H10, H11⟩, H10, H13⟩, mul_ne_zero (H2) (H1)⟩,
      H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : a1 + b1 * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : a2 + b2 * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow x n = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize P.pow (a1 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : a1 + b1 * X1 = D1 at *
  generalize eD2 : a2 + b2 * X1 = D2 at *
  generalize eD3 : m + 2 * n * p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  linear_combination (-(X2 * X3 * X4 * X1 * n * p)) * hq1

theorem rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0
      else if key = "a1" ∨ key = "a2" then 2 else if key = "b1" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction.conditions := by
  norm_num [rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction with
    id := "integration.rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:31"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.result rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, H3, H5, H6, hp⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n
      * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a1 + b1
      * P.pow x n) (e := p + 1) (r := P.pow (a1 + b1
      * P.pow x n) p * (a1 + b1 * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x n) p * (a2 + b2 * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a1 + b1
      * P.pow x n) (e := p + 1 + -1) (r := P.pow (a1 + b1
      * P.pow x n) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := a2 + b2
      * P.pow x n) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn4 : 2 * a1 * a2 * n * (p + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) H3) H6) H5) hp
  have hn3 : 2 * a1 * a2 * c * n * (p + 1) ≠ 0 := by
    rw [show 2 * a1 * a2 * c * n * (p + 1) = c * (2 * a1 * a2 * n * (p + 1)) by ring]
    exact mul_ne_zero H1 hn4
  refine ⟨⟨⟨H8, H9, hp4.1⟩, H9, hp5.1⟩, ⟨⟨⟨⟨hp1.1, H9, hp4.1⟩, H9, hp5.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : p + 1 ≠ 0 := hp
  generalize P.pow x n = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize P.pow (a1 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination (X2 * X3 * X4 * X1 * n * (p + 1)) * hq1

theorem rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0
      else if key = "a1" ∨ key = "a2" then 2 else if key = "b1" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.conditions := by
  norm_num [rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

end OSR.Rubi
