module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Affine–quadratic recurrences with only their written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI #73: retain nonzero written divisors without the recurrence selectors. -/
def rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction with
  id := "integration.rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:73"
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.conditions rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.body
        rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.result rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hp, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : p + 1 ≠ 0 := hp
  have hn4 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (-1)
        * (a * e ^ 2 - b * d * e + c * d ^ 2) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨H7, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn7 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_real : rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- RUBI #113: retain nonzero written divisors without the recurrence selectors. -/
def rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction with
  id := "integration.rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:113"
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.conditions rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.result
        rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, hp⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : p + 1 ≠ 0 := hp
  have hn4 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (-1)
        * (a * e ^ 2 - b * d * e + c * d ^ 2) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_real : rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- RUBI #114: retain nonzero written divisors without the recurrence selectors. -/
def rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:114"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "a") (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result
        rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hp, H5⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := hp
  have hn3 : 2 * a * (p + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * a * (p + 1) * (c * d ^ 2 + a * e ^ 2) = 2 * (a * e ^ 2 + c * d ^ 2) * a
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)
  refine ⟨⟨H7, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule114LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- RUBI #117: retain nonzero written divisors without the recurrence selectors. -/
def rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReduction with
  id := "integration.rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:117"
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "m") (.int (-1))] }

theorem rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.conditions rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.result
        rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H2, H4⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H4) (by linear_combination h)
  have hn2 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn3 : (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1) * (a * e ^ 2 - b * d
        * e + c * d ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨hp1.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_real : rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule117LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- RUBI #118: retain nonzero written divisors without the recurrence selectors. -/
def rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:118"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "m") (.int (-1))] }

theorem rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result
        rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn3 : (m + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + a * e ^ 2) = (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨hp1.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule118LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
