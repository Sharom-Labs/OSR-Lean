module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules011To017
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConditionWeakening

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients with
  id := "integration.rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:25"
  conditions := [.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int (-3))) (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.conditions rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.body rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.result rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hm, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hc0 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by simp [h])
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := c * x) (e := m + -1 * 1) (r := P.pow (c
      * x) m * (c * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (5 * 4⁻¹)
      * (a + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + -1 * 1 + -1) (r := P.pow (c
      * x) m * ((c * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (5
      * 4⁻¹) * ((a + b * x ^ 2) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c * x) (e := m + -1 * 2) (r := P.pow (c
      * x) m * ((c * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : 2 * m - 3 ≠ 0 := fun h => hm (by linear_combination h)
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : b * (2 * m + -1 * 3) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
      * x ^ 2)⁻¹) ≠ 0 := by
    rw [show b * (2 * m + -1 * 3) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
        * x ^ 2)⁻¹) = (((2 * m) - 3) * P.pow (a + b * x ^ 2) (5 * 4⁻¹) * b) / ((a + b
        * x ^ 2)) by (generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H4)) ((L.pow.ne_zero _ _ H6))
  have hn3 : b * (2 * m + -1 * 3) ≠ 0 := by
    rw [show b * (2 * m + -1 * 3) = ((2 * m) - 3) * b by (field_simp; ring)]
    exact mul_ne_zero (hn1) (H4)
  refine ⟨⟨hp5.1, Or.inr H6, H7⟩, ⟨⟨hp1.1, Or.inr hp2.1, hn2⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination c * h)
  have hn5 : 2 * m + -1 * 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *
  generalize eD1 : 2 * m + -1 * 3 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.conditions rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.body rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.result rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have ho := (hs (.gt (.var "m") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients])).2.2
      simp [evalWithPowers, L.pow.pow_neg_one] at ho
      have hm : 2 * env "m" + (-3 : 𝕜) ≠ 0 := fun h =>
        O.combination _ _ _ _ 1 1 0 (by decide) ho ho (by push_cast; linear_combination h)
      simp [rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hm]
      simpa [evalWithPowers] using (hs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients])).2.2)
    (rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_real : rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_real : rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_complex : rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.complex .complex

def rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients with
  id := "integration.rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:26"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.conditions rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.body rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.result rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hm, H2⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have H1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by simp [h])
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m
      * (c * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (5 * 4⁻¹)
      * (a + b * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c
      * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (5
      * 4⁻¹) * ((a + b * x ^ 2) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c * x) (e := m + 2) (r := P.pow (c * x) m
      * (c * x) ^ 2) 1 2 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : 2 * m + 2 ≠ 0 := fun h => hm (by linear_combination (1 / 2) * h)
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : a * c * (m + 1) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
      * x ^ 2)⁻¹) ≠ 0 := by
    rw [show a * c * (m + 1) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
        * x ^ 2)⁻¹) = (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * a * c * ((2 * m) + 2)) / (2 * (a + b
        * x ^ 2)) by (generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H2)) (H1)) (hn1)) (mul_ne_zero
        (by norm_num) ((L.pow.ne_zero _ _ H5)))
  have hn3 : 2 * a * c ^ 2 * (m + 1) ≠ 0 := by
    rw [show 2 * a * c ^ 2 * (m + 1) = a * ((2 * m) + 2) * c ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (H2) (hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨hp5.1, Or.inr H5, H6⟩, ⟨⟨hp1.1, Or.inr hp2.1, hn2⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := by
    rw [show m + 1 = (1 / 2) * ((2 * m) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn1)
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.conditions rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.body rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.result rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have ho := (hs (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients])).2.2
      simp [evalWithPowers, L.pow.pow_neg_one] at ho
      have hm : env "m" + 1 ≠ 0 := fun h =>
        O.combination _ _ _ _ 1 1 0 (by decide) ho ho (by push_cast; linear_combination -2 * h)
      simp [rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hm]
      simpa [evalWithPowers] using (hs (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients])).2.2)
    (rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_real : rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_real : rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_complex : rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.conditions rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.body rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.result rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (1
      * 4⁻¹) * (a + b * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 5 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (1 * 4⁻¹)
      * (a + b * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one, one_mul])
  simp only [hp1.2, hp2.2]
  have hn1 : c ^ 2 - 4 * 0 * 0 ≠ 0 := by
    rw [show c ^ 2 - 4 * 0 * 0 = c ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn2 : x ≠ 0 := fun h => E.quadratic 0 c 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn1
          (by linear_combination c * h)
  have hn3 : c * x ≠ 0 := by
    rw [show c * x = c * x by ring]
    exact mul_ne_zero (H1) (hn2)
  refine ⟨⟨H4, Or.inr hp2.1, mul_ne_zero (H6) ((L.pow.ne_zero _ _ H5))⟩, ⟨⟨H4, Or.inr H5, H6⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X1 at *
  generalize I.root (c * x) 2 = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients_holds_real : rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients_holds_complex : rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.conditions rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.body rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.result rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 2) (e := 3 * 4⁻¹) (r := (P.pow (a + b * x ^ 2) (1
      * 4⁻¹))⁻¹ * (a + b * x ^ 2)) (-1) 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 3 * 4⁻¹ + -1) (r := (P.pow (a + b * x ^ 2) (1
      * 4⁻¹))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one,
          one_mul])
  have hn1 : c ^ 2 - 4 * 0 * 0 ≠ 0 := by
    rw [show c ^ 2 - 4 * 0 * 0 = c ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn2 : x ≠ 0 := fun h => E.quadratic 0 c 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn1
          (by linear_combination c * h)
  have hn3 : c * x ≠ 0 := by
    rw [show c * x = c * x by ring]
    exact mul_ne_zero (H1) (hn2)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := c * x) (e := 3 * 2⁻¹) (r := I.root (c * x) 2 * (c
      * x)) 1 (L.root_pow _ _ H4 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn4 : I.root (c * x) 2 * (c * x) * P.pow (a + b * x ^ 2) (1 * 4⁻¹) ≠ 0 := by
    rw [show I.root (c * x) 2 * (c * x) * P.pow (a + b * x ^ 2) (1 * 4⁻¹) = P.pow (a + b
        * x ^ 2) (1 * 4⁻¹) * c * x * I.root (c * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H1)) (hn2)) ((L.root_ne_zero H4 hn3))
  have hn5 : b * I.root (c * x) 2 ≠ 0 := by
    rw [show b * I.root (c * x) 2 = b * I.root (c * x) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero H4 hn3))
  refine ⟨⟨⟨Or.inr hp3.1, Or.inr H5⟩, hn4⟩, ⟨⟨⟨Or.inr hp1.1, H4, hn5⟩,
      mul_ne_zero (by norm_num) (H3)⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c * x) 2 ≠ 0 := (L.root_ne_zero H4 hn3)
  have hs1 := L.root_sq _ H4
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X1 at *
  generalize I.root (c * x) 2 = X2 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : c = X2 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  field_simp
  field_simp
  ring

theorem rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients_holds_real : rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients_holds_complex : rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
