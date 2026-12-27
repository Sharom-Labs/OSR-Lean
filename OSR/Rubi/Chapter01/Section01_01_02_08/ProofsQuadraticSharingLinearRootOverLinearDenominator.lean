module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Recurrences where a linear factor divides the quadratic -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem shared_root_quadratic_constant {a b c d : 𝕜}
    (h : b * c ^ 2 + a * d ^ 2 = 0) (hd : d ≠ 0) : a = -(b * c ^ 2) / d ^ 2 :=
  (eq_div_iff (pow_ne_zero 2 hd)).2 (by linear_combination h)

private theorem shift_down_one [CharZero 𝕜] (L : InterpretationLaws I P)
    {x m : 𝕜} (h : P.powDefined x m) :
    P.powDefined x (m + -1) ∧ P.pow x (m + -1) = P.pow x m * x⁻¹ :=
  L.shift 1 (-1) h rfl (by push_cast; ring) (by simp)

private theorem shift_down_two [CharZero 𝕜] (L : InterpretationLaws I P)
    {x m : 𝕜} (h : P.powDefined x m) :
    P.powDefined x (m + -1 * 2) ∧ P.pow x (m + -1 * 2) = P.pow x m * (x ^ 2)⁻¹ :=
  L.shift 1 (-2) h rfl (by push_cast; ring) (by simp)

def rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction with
  id := "integration.rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:53"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)] }

theorem rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.conditions rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.body rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.result rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hq1, hq2, H1, H4, hp0⟩ := hc
  have hn1 := pow_ne_zero 2 H4
  have H2 : b ≠ 0 := by
    intro h
    exact (mul_ne_zero H1 hn1) (by simpa [h] using hq1)
  have H3 : c ≠ 0 := by
    intro h
    exact (mul_ne_zero H1 hn1) (by simpa [h] using hq1)
  obtain rfl := shared_root_quadratic_constant hq1 H4
  obtain rfl : p = (-m - 1) / 2 := by linear_combination (1 / 2) * hq2
  have hn2 : m + 1 ≠ 0 := fun h => hp0 (by linear_combination (-1 / 2) * h)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := ((-m - 1) / 2) + 1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((-m - 1) / 2) * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := shift_down_one L H5
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := ((-m - 1) / 2) + 1 + -1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((-m - 1) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 : P.powDefined x (m + -1 * 1) ∧ P.pow x (m + -1 * 1) = P.pow x m * x⁻¹ := by
    simpa only [mul_one] using hp3
  simp only [hp2.2, hp3.2, hp4.2, hp5.2]
  have hn3 : 2 * (-(b * c ^ 2) / d ^ 2) * d * ((-m - 1) / 2) * (c + d * x) ≠ 0 := by
    rw [show 2 * (-(b * c ^ 2) / d ^ 2) * d * ((-m - 1) / 2) * (c + d
        * x) = ((m + 1) * b * c ^ 2 * (c + d * x)) / (d) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn2) (H2)) (pow_ne_zero _ H3)) (H7))
        (H4)
  have hn4 : 2 * d * ((-m - 1) / 2) ≠ 0 := by
    rw [show 2 * d * ((-m - 1) / 2) = (-1) * d * (m + 1) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)
  refine ⟨⟨hp5.1, H6⟩, ⟨⟨⟨H5, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ((-m - 1) / 2) = X1 at *
  generalize P.pow x m = X2 at *
  generalize eD1 : c + d * x = D1 at *
  have hm0 : -m - 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_real : rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_complex : rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction with
  id := "integration.rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:54"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)] }

theorem rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.conditions rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.body rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.result rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H2, H4, hn2⟩ := hc
  obtain rfl := shared_root_quadratic_constant hq1 H4
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp2 : P.powDefined x (m + -1 * 1) ∧ P.pow x (m + -1 * 1) = P.pow x m * x⁻¹ := by
    simpa only [mul_one] using shift_down_one L H5
  have hp3 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 : P.powDefined x (m + -1 * 1 + -1) ∧ P.pow x (m + -1 * 1 + -1) = P.pow x m * (x ^ 2)⁻¹ := by
    rw [show m + -1 * 1 + -1 = m + -1 * 2 by ring]
    exact shift_down_two L H5
  have hp5 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := shift_down_two L H5
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : 2 * b * p * (c + d * x) ≠ 0 := by
    rw [show 2 * b * p * (c + d * x) = 2 * b * p * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2)) (H7)
  have hn4 : 2 * d ^ 2 * p ≠ 0 := by
    rw [show 2 * d ^ 2 * p = 2 * p * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (pow_ne_zero _ H4)
  refine ⟨⟨hp6.1, H6⟩, ⟨⟨⟨hp2.1, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize P.pow x m = X2 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_real : rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_complex : rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReduction with
  id := "integration.rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:120"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)] }

theorem rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.conditions rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.body rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.result rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H2, H5, H4⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H7, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H9)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H5))) (H4)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow x m = X2 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  linear_combination -X2 * X1 * x ^ 2 * ((m + 2 * p + 3) * c + (m + 2 * p + 2) * d * x) * hq1

theorem rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_real : rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_complex : rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
