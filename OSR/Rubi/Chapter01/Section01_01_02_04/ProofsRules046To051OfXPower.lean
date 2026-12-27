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

def rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion with
  id := "integration.rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:69"
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads

theorem rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.conditions rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.body rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.result rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "q" = q, env "a" = a,
      env "b" = b at *
  have H8 := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have he : e ≠ 0 := fun hz => (L.pow.ne_zero _ _ H9) (by simp [hz])
  have hp1 := L.shift (v := e * x) (e := m + -1 * 2) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨hp1.1, H10⟩, H11⟩, ⟨H8, H8⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination e * h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions]))
    (rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ => rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ => rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ => rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ => rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate : CalculusRule := {rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction.heads

def rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate with
  id := "integration.rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:64"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads

theorem rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.conditions rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.result rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H4, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have he : e ≠ 0 := fun hz => (L.pow.ne_zero _ _ H9) (by simp [hz])
  have hp1 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + -1 * 1 + -1) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + -1 * 2) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : b * (m + 2 * (p + q) + 1) ≠ 0 := by
    rw [show b * (m + 2 * (p + q) + 1) = b * (m + 2 * p + 2 * q + 1) by ring]
    exact mul_ne_zero (H4) (H8)
  refine ⟨⟨⟨hp6.1, H10⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn1⟩, hn1⟩, ?_⟩
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination e * h)
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : m + 2 * (p + q) + 1 ≠ 0 := fun h => H8 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * (p + q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.conditions rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.body
        rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.result rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions]))
    (rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- `rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate : CalculusRule := {rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction.heads

def rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate with
  id := "integration.rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:65"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads

theorem rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.conditions rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.result rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H4, H7, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have he : e ≠ 0 := fun hz => (L.pow.ne_zero _ _ H10) (by simp [hz])
  have hp1 := L.shift (v := e * x) (e := m + -1 * 3) (r := P.pow (e * x) m * ((e
      * x) ^ 3)⁻¹) 1 (-3) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + -1 * 3 + -1) (r := P.pow (e * x) m * ((e
      * x) ^ 4)⁻¹) 1 (-4) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := e * x) (e := m + -1 * 4) (r := P.pow (e * x) m * ((e
      * x) ^ 4)⁻¹) 1 (-4) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : b * d * (m + 2 * (p + q) + 1) ≠ 0 := by
    rw [show b * d * (m + 2 * (p + q) + 1) = b * d * (m + 2 * p + 2 * q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H7)) (H9)
  refine ⟨⟨⟨hp7.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn1⟩, hn1⟩, ?_⟩
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination e * h)
  have hn3 : m + 2 * (p + q) + 1 ≠ 0 := fun h => H9 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : m + 2 * (p + q) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.conditions rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.body
        rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.result rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions]))
    (rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions.heads, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.heads, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:66"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H3, H6, hn1⟩ := hc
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
  have hp7 := L.shift (v := e * x) (e := m + 2) (r := P.pow (e * x) m * (e * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : a * c * e * (m + 1) ≠ 0 := by
    rw [show a * c * e * (m + 1) = a * c * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H6)) (H2)) (hn1)
  have hn3 : a * c * e ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * c * e ^ 2 * (m + 1) = a * c * (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H6)) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp7.1, H10⟩, H11⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "m" (by simp [rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi
