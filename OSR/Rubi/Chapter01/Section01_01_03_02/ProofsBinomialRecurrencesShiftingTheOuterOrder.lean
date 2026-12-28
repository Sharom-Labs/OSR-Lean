module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Binomial recurrences shifting the outer order -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction with
    id := "integration.rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:19"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0)] }

private theorem rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors.body rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors.result rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm, rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  have H1 := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H6)
  have hp2 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨H6, H7, hp6.1⟩, ⟨⟨⟨hp2.1, H7, H8⟩, mul_ne_zero (H2) (H1)⟩, H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : a + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : m + n * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction.conditions := by
  norm_num [rubi01_01_03_02Rule021XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction with
    id := "integration.rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:30"
    conditions := [.ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors.body rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors.result rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm, rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨H3, hn, hp⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H5)
  have hp2 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := hp
  have hn2 : a * c * n * (p + 1) ≠ 0 := by
    rw [show a * c * n * (p + 1) = a * c * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H1)) hn) (hn1)
  have hn3 : a * n * (p + 1) ≠ 0 := by
    rw [show a * n * (p + 1) = a * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) hn) (hn1)
  refine ⟨⟨H5, H6, hp5.1⟩, ⟨⟨⟨hp2.1, H6, hp5.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx2 : n ≠ 0 := hn
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction.conditions := by
  norm_num [rubi01_01_03_02Rule030XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

end OSR.Rubi
