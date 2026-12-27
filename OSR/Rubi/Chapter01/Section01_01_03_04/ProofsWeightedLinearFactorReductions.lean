module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Weighted binomial recurrences with a linear factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction with
  id := "integration.rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:22"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions.conditions rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions.body rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions.result rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions, rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d at *
  obtain ⟨H4, H5, H6, hn1⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2]
  have hn2 : a * b * e * n * (p + 1) ≠ 0 := by
    rw [show a * b * e * n * (p + 1) = a * b * e * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H2)) (H6)) (hn1)
  have hn3 : a * b * n * (p + 1) ≠ 0 := by
    rw [show a * b * n * (p + 1) = a * b * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H6)) (hn1)
  refine ⟨⟨H9, H10, hp4.1⟩, ⟨⟨⟨hp1.1, H10, hp4.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions.heads rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions.heads rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


def rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction with
  id := "integration.rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:23"
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.conditions rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.body rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.result rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions, rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a1" = a1, env "b1" = b1, env "non2" = non2,
      env "p" = p, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, hq1, H4, H6, H7, H10, hn1⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H11, H12, H13⟩, H14, H15⟩, H16⟩ := hF
  have H1 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H11)).1
  have hp1 := L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) 2 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow x (n * 2⁻¹) * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n * 2⁻¹)) p * (-(a2
      * b1) / b2 + b1 * P.pow x (n * 2⁻¹))) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p * (a2 + b2 * P.pow x (n * 2⁻¹))) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 : -(a2 * b1) / b2 * a2 * b1 * b2 * e * n * (p + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * b1 * b2 * e * n * (p + 1) = (-1) * e * n * (p + 1) * a2 ^ 2
        * b1 ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1))
        (H10)) (hn1)) (pow_ne_zero _ H6)) (pow_ne_zero _ H4)
  have hn3 : -(a2 * b1) / b2 * a2 * b1 * b2 * n * (p + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * b1 * b2 * n * (p + 1) = (-1) * n * (p + 1) * a2 ^ 2
        * b1 ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H10)) (hn1))
        (pow_ne_zero _ H6)) (pow_ne_zero _ H4)
  refine ⟨⟨⟨H11, H12, hp5.1⟩, H12, hp6.1⟩, ⟨⟨⟨⟨hp2.1, H12, hp5.1⟩, H12, hp6.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x (n * 2⁻¹) = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.heads rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.heads rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
