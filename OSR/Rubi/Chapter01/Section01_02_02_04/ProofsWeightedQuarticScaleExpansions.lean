module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules061To072OfXPowerTimesQuarticPowerOverQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Quartic expansions with no integrality test on the quartic exponent

Use the quartic itself as the common scale of the two residual integrands, instead of
its square root. The changes to the two residual integrands cancel in their weighted
sum. This introduces no domain condition: a defined parameter power of the quartic
already requires the quartic to be nonzero.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem weighted_quartic_scale_ne_zero (L : InterpretationLaws I P) {q d p : 𝕜}
    (hq : P.powDefined q p) (hd : d ≠ 0) : q ≠ 0 ∧ d * q ≠ 0 ∧ P.pow q p * q ≠ 0 := by
  have h := L.pow.ne_zero _ _ hq
  exact ⟨h, mul_ne_zero hd h, mul_ne_zero (L.alg.ne_zero _ _ hq) h⟩

/-- Rubi 4.17.3.0 1.2.2.4 #61, with a nonzero quartic scale instead of a square root. -/
def rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale : CalculusRule :=
  let Q : Expr := (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
  { rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale"
    conditions := rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions.tail
    integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) Q) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow Q (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .mul (.int 2) (.var "p"))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2))))) (.pow (.var "x") (.var "m"))) (.app2 .mul (.pow Q (.var "p")) Q)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

def rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.result rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale, rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, List.tail_cons, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTz, hDs, hscale⟩ := weighted_quartic_scale_ne_zero L hT hD
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz2 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize (a + b * x ^ 2 + c * x ^ 4) = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


/-- Rubi 4.17.3.0 1.2.2.4 #62, with a nonzero quartic scale instead of a square root. -/
def rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale : CalculusRule :=
  let Q : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
  { rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale"
    conditions := rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions.tail
    integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) Q) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow Q (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .mul (.int 2) (.var "p"))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2))))) (.pow (.var "x") (.var "m"))) (.app2 .mul (.pow Q (.var "p")) Q)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

def rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.result rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale, rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, List.tail_cons, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTz, hDs, hscale⟩ := weighted_quartic_scale_ne_zero L hT hD
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz2 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize (a + c * x ^ 4) = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


/-- Rubi 4.17.3.0 1.2.2.4 #65, with a nonzero quartic scale instead of a square root. -/
def rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale : CalculusRule :=
  let Q : Expr := (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
  { rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale"
    conditions := rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions.tail
    integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) Q) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow Q (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1)))))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2))))) (.app2 .mul (.pow Q (.var "p")) Q)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

def rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.result rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale, rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, List.tail_cons, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTz, hDs, hscale⟩ := weighted_quartic_scale_ne_zero L hT hD
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * m * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz2 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize (a + b * x ^ 2 + c * x ^ 4) = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


/-- Rubi 4.17.3.0 1.2.2.4 #66, with a nonzero quartic scale instead of a square root. -/
def rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale : CalculusRule :=
  let Q : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
  { rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale"
    conditions := rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions.tail
    integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) Q) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow Q (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1)))))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2))))) (.app2 .mul (.pow Q (.var "p")) Q)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

def rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.result rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale, rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, List.tail_cons, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTz, hDs, hscale⟩ := weighted_quartic_scale_ne_zero L hT hD
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * m * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz2 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize (a + c * x ^ 4) = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


/-- The integer exponent `p = 1` is admitted at `x = 1`, with `m = 2`. -/
private def weightedQuarticSample {𝕜 : Type} [Field 𝕜] : String → 𝕜
  | "d" => -2
  | "m" => 2
  | _ => 1

private def ScaleExamples (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
    (AllConditionsHold I P weightedQuarticSample rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined I P weightedQuarticSample rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold I P weightedQuarticSample rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined I P weightedQuarticSample rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold I P weightedQuarticSample rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined I P weightedQuarticSample rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold I P weightedQuarticSample rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined I P weightedQuarticSample rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body)

private theorem quartic_scale_samples [CharZero 𝕜] (L : InterpretationLaws I P)
    (h1 : I.rootDefined 1 2)
    (hP1 : ∀ p, P.powDefined 1 p) (hP2 : ∀ p, P.powDefined 2 p)
    (hP3 : ∀ p, P.powDefined 3 p) (hP5 : ∀ p, P.powDefined 5 p)
    (hP7 : ∀ p, P.powDefined 7 p) : ScaleExamples I P := by
  norm_num [ScaleExamples,
    rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale,
    rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale,
    rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale,
    rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale,
    rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    weightedQuarticSample, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, L.pow.pow_two, L.pow.pow_neg_one,
    zpow_ofNat, h1, hP1, hP2, hP3, hP5, hP7]

example : ScaleExamples FieldInterpretation.real PowerExtension.real := by
  refine quartic_scale_samples InterpretationLaws.real (by norm_num [real_root_defined_two_iff])
    ?_ ?_ ?_ ?_ ?_
  all_goals intro p; exact Or.inl (by norm_num)

example : ScaleExamples FieldInterpretation.complex PowerExtension.complex := by
  refine quartic_scale_samples InterpretationLaws.complex
    ⟨intValue_complex_two, Or.inl (by norm_num [Complex.slitPlane])⟩
    ?_ ?_ ?_ ?_ ?_
  all_goals intro p; exact Or.inl (by norm_num [Complex.slitPlane])

end OSR.Rubi
