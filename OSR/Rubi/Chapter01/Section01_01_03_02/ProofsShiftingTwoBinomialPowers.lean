module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Shift recurrences for two opposite binomial powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:14"
  conditions := [.eq (.app2 .mul
      (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2")))
      (.app2 .add (.app2 .add (.var "m") (.int 1)) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))))) (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions.conditions rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions.body rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions.result rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨hq1, ha1, ha2, hm⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + 2
      * n) (r := P.pow x m
      * P.pow x n ^ 2) 1 2 0 H11 H12
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a1 + b1 * P.pow x n) (e := p + 1) (r := P.pow (a1 + b1 * P.pow x n) p * (a1 + b1 * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p
      * (a2 + b2 * P.pow x n)) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a1 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow (a1 + b1 * P.pow x n) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x n) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 := mul_ne_zero (mul_ne_zero ha1 ha2) hm
  refine ⟨⟨⟨hp4.1, H12, H13⟩, H12, H15⟩, ⟨⟨⟨⟨hp1.1, H12, hp5.1⟩, H12, hp6.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x n = X1 at *
  generalize P.pow x m = X2 at *
  generalize P.pow (a1 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination (X2 * X3 * X4 * X1) * hq1

theorem rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_real : rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_complex : rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex


def rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:16"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions.conditions rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions.body rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions.result rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ha1, ha2, hn, hp⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, H15, H16⟩ := hF
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a1 + b1 * P.pow x n) (e := p + 1) (r := P.pow (a1 + b1 * P.pow x n) p * (a1 + b1 * P.pow x n)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p
      * (a2 + b2 * P.pow x n)) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a1 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow (a1 + b1 * P.pow x n) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x n) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : p + 1 ≠ 0 := fun h => hp (by linear_combination h)
  have hc0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H12)).1
  have hn3 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : 𝕜) ≠ 0) ha1) ha2) hn) hn1
  have hn2 : 2 * a1 * a2 * c * n * (p + 1) ≠ 0 := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_ne_zero hn3 hc0
  refine ⟨⟨⟨H12, H13, hp4.1⟩, H13, hp5.1⟩, ⟨⟨⟨⟨hp1.1, H13, hp4.1⟩, H13, hp5.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow x n = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize P.pow (a1 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination (X2 * X3 * X4 * X1 * n * (p + 1)) * hq1

theorem rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_real : rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_complex : rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
