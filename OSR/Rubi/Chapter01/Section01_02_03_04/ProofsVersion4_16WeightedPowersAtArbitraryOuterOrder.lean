module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsUnreleasedRules119To120AndVersion4_16Rules081To084OfXPowerAndBinomialPower
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules112To115AndUnreleasedRules119To120AndVersion4_16Rules011To084OfXPowerWithGeneralForms
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section

/-! # Power reductions without outer-order selectors -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence without the original restrictions on the outer order. -/
def rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReduction with
    id := "integration.rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:81"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.body rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.result
        rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReduction] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H7, H6, hp⟩ := hc
  obtain ⟨⟨H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H11)
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H15 ⊢
  generalize hQ : a + b * P.pow x n + c * P.pow x n ^ 2 = Q at H15 ⊢
  have hQ0 := L.pow.ne_zero _ _ H15
  have hp7 := L.shift (v := Q) (e := p + 1) (r := P.pow Q p * Q) 1 1 H15 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := Q) (e := p + 1 + -1) (r := P.pow Q p) 1 0 H15 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  have hn2 : p + 1 ≠ 0 := hp
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : a * f * n * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * f * n * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * f * n
        * (p + 1) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H2))
        (H6)) (hn2)) (hn3)
  have hn5 : a * n * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * n * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * n * (p + 1) * (4
        * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H6)) (hn2)) (hn3)
  refine ⟨⟨⟨H11, ⟨H12, hp1.1⟩, hp7.1⟩, H12⟩, ⟨⟨⟨⟨hp2.1, ⟨H12, hp1.1⟩, hp7.1⟩, H12⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn7 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow Q p = X3 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst Q eD2 eD3
  ring

theorem rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- A defined instance outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Version4_16Rule081XPowerTimesBinomialTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq,
    List.cons_append, List.nil_append]
  all_goals first | exact ⟨-1, by norm_num⟩ | exact ⟨1, by norm_num⟩

/-- The recurrence without the original restrictions on the outer order. -/
def rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReduction with
    id := "integration.rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:82"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.body rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.result
        rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReduction] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H6, H5, hp⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H12 ⊢
  generalize hQ : a + c * P.pow x n ^ 2 = Q at H12 ⊢
  have hQ0 := L.pow.ne_zero _ _ H12
  have hp7 := L.shift (v := Q) (e := p + 1) (r := P.pow Q p * Q) 1 1 H12 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := Q) (e := p + 1 + -1) (r := P.pow Q p) 1 0 H12 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  have hn2 : p + 1 ≠ 0 := hp
  have hn3 : 2 * a * f * n * (p + 1) ≠ 0 := by
    rw [show 2 * a * f * n * (p + 1) = 2 * a * f * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H1)) (H5)) (hn2)
  have hn4 : 2 * a * n * (p + 1) ≠ 0 := by
    rw [show 2 * a * n * (p + 1) = 2 * a * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H5)) (hn2)
  refine ⟨⟨⟨H9, hp1.1, hp7.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, H10⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow Q p = X3 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst Q eD2
  ring

theorem rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- A defined instance outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Version4_16Rule082XPowerTimesBinomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq,
    List.cons_append, List.nil_append]
  all_goals first | exact ⟨-1, by norm_num⟩ | exact ⟨1, by norm_num⟩

end OSR.Rubi
