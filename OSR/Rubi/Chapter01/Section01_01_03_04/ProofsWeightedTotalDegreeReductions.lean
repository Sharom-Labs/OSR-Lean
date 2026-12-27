module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Weighted recurrences with the total-degree denominator -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Differentiating the monomial only shifts its exponent by an integer. -/
private theorem monomial_derivative_power [CharZero 𝕜] (L : InterpretationLaws I P)
    {x n : 𝕜} (h : P.powDefined x n) : P.pow x (n + -1) = P.pow x n * x⁻¹ :=
  (L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) h rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])).2

def rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:39"
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)] }

noncomputable def rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions.conditions rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions.body
        rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions.result rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  have H8 := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  have hp4 := monomial_derivative_power L H10
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp2.2, hp3.2, hp4]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q * (c + d
      * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : m + p * n + q * n + 1 ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : e * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show e * (m + n * (p + q) + 1) = e * (m + p * n + q * n + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : m + n * (p + q) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H9, H10, hp7.1⟩, H10, hp8.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, H10, H11⟩, H10, H13⟩, hn2⟩,
      hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : a + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : c + d * X2 = D2 at *
  generalize eD3 : m + n * (p + q) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions.heads rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions.heads, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions.heads rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions.heads, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


def rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:40"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)] }

noncomputable def rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions.conditions rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions.body
        rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions.result rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H5, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H10)).1
  have hp4 := monomial_derivative_power L H11
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp2.2, hp3.2, hp4]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1 + -1) (r := P.pow (c + d * P.pow x n) q
      * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 2) (r := P.pow (c + d * P.pow x n) q
      * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : m + p * n + q * n + 1 ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : b * e * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show b * e * (m + n * (p + q) + 1) = b * e * (m + p * n + q
        * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H2)) (hn1)
  have hn3 : b * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show b * (m + n * (p + q) + 1) = b * (m + p * n + q * n + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨H10, H11, H12⟩, H11, hp9.1⟩, H11⟩, ⟨⟨⟨⟨hp2.1, H11, hp5.1⟩, H11, hp6.1⟩,
      hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn4 : m + n * (p + q) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + n * (p + q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions.heads rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions.heads, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions.heads rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions.heads, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
