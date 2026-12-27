module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules028To067
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_04.PowerRecurrenceConditionTransport

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:60"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H3, hn1⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have H2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1 + -1) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 2) (r := P.pow (e * x) m * (e * x) ^ 2) 1 2 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 2) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 : a * e * (m + 1) ≠ 0 := by
    rw [show a * e * (m + 1) = a * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : a * e ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * e ^ 2 * (m + 1) = a * (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp7.1, H9⟩, hp8.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "m" (by simp [rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:61"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H3, hn1⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have H2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 2) (r := P.pow (e * x) m * (e * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : a * e * (m + 1) ≠ 0 := by
    rw [show a * e * (m + 1) = a * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : a * e ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * e ^ 2 * (m + 1) = a * (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp6.1, H10⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "m" (by simp [rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

/-- `rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate : CalculusRule := {rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction.heads

def rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate with
  id := "integration.rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:62"
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads

theorem rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.conditions rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.result rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  have H8 := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have H2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : e * (m + 2 * (p + q) + 1) ≠ 0 := by
    rw [show e * (m + 2 * (p + q) + 1) = e * (m + 2 * p + 2 * q + 1) by ring]
    exact mul_ne_zero (H2) (H8)
  have hn2 : m + 2 * (p + q) + 1 ≠ 0 := fun h => H8 (by linear_combination h)
  refine ⟨⟨⟨H9, hp5.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H10⟩, H11⟩, hn1⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  generalize eD3 : m + 2 * (p + q) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.conditions rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.body
        rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.result rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions]))
    (rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- `rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate : CalculusRule := {rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction.heads

def rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate with
  id := "integration.rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:63"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads

theorem rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.conditions rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.result rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H5, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have H2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1 + -1) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 2) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : b * e * (m + 2 * (p + q) + 1) ≠ 0 := by
    rw [show b * e * (m + 2 * (p + q) + 1) = b * e * (m + 2 * p + 2 * q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H2)) (H9)
  have hn2 : b * (m + 2 * (p + q) + 1) ≠ 0 := by
    rw [show b * (m + 2 * (p + q) + 1) = b * (m + 2 * p + 2 * q + 1) by ring]
    exact mul_ne_zero (H5) (H9)
  refine ⟨⟨⟨H10, H11⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn1⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : m + 2 * (p + q) + 1 ≠ 0 := fun h => H9 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * (p + q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.conditions rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.body
        rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.result rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions]))
    (rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
