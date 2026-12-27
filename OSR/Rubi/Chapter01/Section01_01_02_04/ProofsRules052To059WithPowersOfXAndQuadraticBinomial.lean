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
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion with
  id := "integration.rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:70"
  conditions := [.ne (.var "d") (.int 0)] }

noncomputable def rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads

theorem rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.conditions rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.body rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.result rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  have H5 := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨hp1.1, hp1.1, H7⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions]))
    (rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ => rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ => rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ => rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ => rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:75"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H4, H5, hn1⟩ := hc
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
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 2) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : a * b * e * 2 * (p + 1) ≠ 0 := by
    rw [show a * b * e * 2 * (p + 1) = 2 * a * b * e * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (H2)) (hn1)
  have hn3 : a * b * 2 * (p + 1) ≠ 0 := by
    rw [show a * b * 2 * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn1)
  refine ⟨⟨⟨H8, hp2.1⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:76"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H4, hn1⟩ := hc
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
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : a * e * 2 * (p + 1) ≠ 0 := by
    rw [show a * e * 2 * (p + 1) = 2 * a * e * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2)) (hn1)
  have hn3 : a * 2 * (p + 1) ≠ 0 := by
    rw [show a * 2 * (p + 1) = 2 * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨⟨H9, hp2.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:77"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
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
  have hn3 : a * e * 2 * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show a * e * 2 * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * a * e
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (H2)) (hn2)
  have hn4 : a * 2 * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show a * 2 * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * a * (p + 1) by ring]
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

theorem rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The first integral has (a + b x^2)^p for the list's (a + b x^2)^(p - 1). -/
def rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected : CalculusRule where
  id := "integration.rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "p", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 200568
  description := "RUBI 1.1.2.4 #71"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:71" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m#71"

theorem rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected.conditions rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected.body
      rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected.result rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hp, hD⟩ := hF
  have hq := L.shift 1 1 hp rfl (e := p + 1) (by push_cast; ring) rfl
  have hB := L.pow.ne_zero _ _ hp
  refine ⟨⟨hp, hq.1, hD⟩, ⟨hc, hc⟩, ?_⟩
  rw [hq.2, zpow_one, zpow_one]
  linear_combination (x * P.pow (a + b * x ^ 2) p) * ((c + d * x ^ 2)⁻¹ * mul_inv_cancel₀ hc -
    b * (b * c + -1 * a * d)⁻¹ * mul_inv_cancel₀ hD)

theorem rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected_holds_real : rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected.HoldsForAllExponents .real := rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected_holds_complex : rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule053XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionCorrected_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
