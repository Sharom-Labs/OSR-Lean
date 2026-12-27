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

def rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:56"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H1, H4, hn2⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have he : e ≠ 0 := fun hz => (L.pow.ne_zero _ _ H8) (by simp [hz])
  have hp1 := L.shift (v := e * x) (e := m + -1 * 3) (r := P.pow (e * x) m * ((e
      * x) ^ 3)⁻¹) 1 (-3) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + -1 * 3 + -1) (r := P.pow (e * x) m * ((e
      * x) ^ 4)⁻¹) 1 (-4) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := e * x) (e := m + -1 * 4) (r := P.pow (e * x) m * ((e
      * x) ^ 4)⁻¹) 1 (-4) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * b * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show 2 * b * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (hn2)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H10⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:57"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H1, hn2⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have he : e ≠ 0 := fun hz => (L.pow.ne_zero _ _ H8) (by simp [hz])
  have hp1 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + -1 * 1 + -1) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := e * x) (e := m + -1 * 2) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show 2 * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H10⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:58"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H1, H4, hn2⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have H2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * a * e * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show 2 * a * e * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * a * e
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (H2)) (hn2)
  have hn4 : 2 * a * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show 2 * a * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (hn2)
  refine ⟨⟨⟨H9, hp2.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:59"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  have hn1 := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have H2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := e * x) (e := m + 2) (r := P.pow (e * x) m * (e * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : e ^ 2 * (m + 1) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) = (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp5.1, hp6.1⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, H8⟩, H9⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "m" (by simp [rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi
