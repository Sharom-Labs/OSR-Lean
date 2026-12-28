module

public import OSR.Rubi.Chapter01.Section01_01_04_01.ProofsRules002To015OfPowerOfXPowerSumByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Improper binomial recurrences at their written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the written divisors, not the recurrence selectors. -/
def rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_01Rule002PowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:2"
    conditions := [.ne (.var "n") (.var "j"),
      .ne (.var "a") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_01Rule002PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨Hn, H4, hn2⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := j + -1 * 1) (r := P.pow x j * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := j + -1 * 1 + -1) (r := P.pow x j * (x ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : j - n ≠ 0 := sub_ne_zero.mpr (Ne.symm Hn)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : a * (n + -1 * j) * (p + 1) * (P.pow x j * x⁻¹) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) * (P.pow x j * x⁻¹) = ((-1) * (j - n) * P.pow x j * a
        * (p + 1)) / (x) by (generalize P.pow x j = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        ((L.pow_ne H8))) (H4)) (hn2)) ((L.pow.ne_zero _ _ H8))
  have hn4 : a * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) = (-1) * (j - n) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (hn2)
  refine ⟨⟨⟨⟨H8, H9⟩, hp5.1⟩, H8, (L.pow_ne H8)⟩, ⟨⟨⟨⟨H8, H9⟩, hp5.1⟩, hp1.1, hn3⟩, hn4⟩, ?_⟩
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H8)
  have hn5 : n + -1 * j ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_01Rule002PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Keep the written divisors, not the recurrence selectors. -/
def rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_01Rule006PowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:6"
    conditions := [.ne (.var "n") (.var "j"),
      .ne (.var "b") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_01Rule006PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨Hn, H3, hn2⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow x n * (x ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : j - n ≠ 0 := sub_ne_zero.mpr (Ne.symm Hn)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : b * (n + -1 * j) * (p + 1) * (P.pow x n * x⁻¹) ≠ 0 := by
    rw [show b * (n + -1 * j) * (p + 1) * (P.pow x n * x⁻¹) = ((-1) * (j - n) * P.pow x n * b
        * (p + 1)) / (x) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        ((L.pow_ne H6))) (H3)) (hn2)) ((L.pow.ne_zero _ _ H5))
  have hn4 : b * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show b * (n + -1 * j) * (p + 1) = (-1) * (j - n) * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, H6, (L.pow_ne H6)⟩, ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, hp1.1, hn3⟩, hn4⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hn5 : n + -1 * j ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_01Rule006PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Keep the written divisors, not the recurrence selectors. -/
def rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_01Rule007PowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:7"
    conditions := [.ne (.var "n") (.var "j"),
      .ne (.var "a") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_01Rule007PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨Hn, H1, hn2⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := j + -1 * 1) (r := P.pow x j * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := j + -1 * 1 + -1) (r := P.pow x j * (x ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : j - n ≠ 0 := sub_ne_zero.mpr (Ne.symm Hn)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : a * (n + -1 * j) * (p + 1) * (P.pow x j * x⁻¹) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) * (P.pow x j * x⁻¹) = ((-1) * (j - n) * P.pow x j * a
        * (p + 1)) / (x) by (generalize P.pow x j = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        ((L.pow_ne H5))) (H1)) (hn2)) ((L.pow.ne_zero _ _ H5))
  have hn4 : a * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) = (-1) * (j - n) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H1)) (hn2)
  refine ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, H5, (L.pow_ne H5)⟩, ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, hp1.1, hn3⟩, hn4⟩, ?_⟩
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H5)
  have hn5 : n + -1 * j ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_01Rule007PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
