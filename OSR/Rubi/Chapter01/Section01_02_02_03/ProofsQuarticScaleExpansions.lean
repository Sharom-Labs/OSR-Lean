module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules064To076OfQuarticPowerOverQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules088To114OfPowersOfQuadraticBinomialAndQuartic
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

private theorem quartic_scale_ne_zero (L : InterpretationLaws I P) {q d p : 𝕜}
    (hq : P.powDefined q p) (hd : d ≠ 0) : q ≠ 0 ∧ d * q ≠ 0 ∧ P.pow q p * q ≠ 0 := by
  have h := L.pow.ne_zero _ _ hq
  exact ⟨h, mul_ne_zero hd h, mul_ne_zero (L.alg.ne_zero _ _ hq) h⟩

/-- Rubi 4.17.3.0 1.2.2.3 #72, with a nonzero quartic scale instead of a square root. -/
def rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale : CalculusRule :=
  let Q : Expr := (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
  { rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale"
    conditions := rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions.tail
    integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) Q) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow Q (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.pow (.var "e") (.app2 .mul (.int 2) (.var "p")))) (.app2 .mul (.pow Q (.var "p")) Q)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

def rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.result rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale, rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion, List.tail_cons, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + -1 * 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTz, hDs, hscale⟩ := quartic_scale_ne_zero L hT hD
  have hd0 : 4 * c * P.pow (e) (2 * p) ≠ 0 := (mul_ne_zero (mul_ne_zero (by norm_num) hf0) hz1)
  refine ⟨by tauto, by tauto, ?_⟩
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + -1 * 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize (a + b * x ^ 2 + c * x ^ 4) = s at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  field_simp
  ring

theorem rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


/-- Rubi 4.17.3.0 1.2.2.3 #73, with a nonzero quartic scale instead of a square root. -/
def rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale : CalculusRule :=
  let Q : Expr := (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
  { rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale"
    conditions := rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions.tail
    integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) Q) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow Q (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .mul (.int 2) (.var "p"))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2))))) (.app2 .mul (.pow Q (.var "p")) Q)) (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

def rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.result rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale, rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion, List.tail_cons, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTz, hDs, hscale⟩ := quartic_scale_ne_zero L hT hD
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz1 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize (a + b * x ^ 2 + c * x ^ 4) = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


/-- Rubi 4.17.3.0 1.2.2.3 #74, with a nonzero quartic scale instead of a square root. -/
def rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale : CalculusRule :=
  let Q : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
  { rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale"
    conditions := rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions.tail
    integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) Q) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow Q (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .mul (.int 2) (.var "p"))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2))))) (.app2 .mul (.pow Q (.var "p")) Q)) (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.pow (.var "x") (.int 2)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

def rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.result rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale, rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion, List.tail_cons, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTz, hDs, hscale⟩ := quartic_scale_ne_zero L hT hD
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz1 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize (a + c * x ^ 4) = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


/-- Rubi 4.17.3.0 1.2.2.3 #90, with a nonzero quartic scale instead of a square root. -/
def rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale : CalculusRule :=
  let Q : Expr := (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
  { rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale"
    conditions := rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions.tail
    integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) Q) (.int (-1))))),
    ("I2", (.app2 .mul (.pow Q (.var "p")) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "d")) (.app2 .mul (.int (-1)) (.var "e"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .mul (.int (-2)) (.var "p"))) (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.pow Q (.var "p")) Q) (.int (-1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

def rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.result rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale, rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion, List.tail_cons, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTz, hDs, hscale⟩ := quartic_scale_ne_zero L hT hD
  have hW := L.alg.ne_zero _ _ hT
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hp1 (e := -2 * p) (by ring)
  have hd0 : P.pow (e) (2 * p) * (I.root (c * a⁻¹) 2 * d + -1 * e) ≠ 0 := (mul_ne_zero hz1 hf0)
  have hd1 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := hf0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize (a + b * x ^ 2 + c * x ^ 4) = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : q0 * d + -1 * e = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


/-- Rubi 4.17.3.0 1.2.2.3 #91, with a nonzero quartic scale instead of a square root. -/
def rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale : CalculusRule :=
  let Q : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
  { rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale"
    conditions := rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions.tail
    integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) Q) (.int (-1))))),
    ("I2", (.app2 .mul (.pow Q (.var "p")) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "d")) (.app2 .mul (.int (-1)) (.var "e"))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .mul (.int (-2)) (.var "p"))) (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.pow Q (.var "p")) Q) (.int (-1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

def rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.result rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale, rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion, List.tail_cons, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTz, hDs, hscale⟩ := quartic_scale_ne_zero L hT hD
  have hW := L.alg.ne_zero _ _ hT
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hp1 (e := -2 * p) (by ring)
  have hd0 : P.pow (e) (2 * p) * (I.root (c * a⁻¹) 2 * d + -1 * e) ≠ 0 := (mul_ne_zero hz1 hf0)
  have hd1 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := hf0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize (a + c * x ^ 4) = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : q0 * d + -1 * e = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.heads], fun E _ =>
    rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


/-- At `x = 1`, all five expansions apply with the integer exponent `p = 1`. -/
private def quarticSample {𝕜 : Type} [Field 𝕜] : String → 𝕜
  | "b" => 4
  | "d" => 5
  | _ => 1

private theorem quartic_scale_samples [CharZero 𝕜] (L : InterpretationLaws I P)
    (h1 : I.rootDefined 1 2) (h12 : I.rootDefined 12 2) (hr : I.root 1 2 = 1)
    (hP1 : ∀ p, P.powDefined 1 p) (hP2 : ∀ p, P.powDefined 2 p)
    (hP6 : ∀ p, P.powDefined 6 p) (hP26 : ∀ p, P.powDefined 26 p) :
    (AllConditionsHold I P quarticSample rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined I P quarticSample rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold I P quarticSample rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined I P quarticSample rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold I P quarticSample rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined I P quarticSample rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold I P quarticSample rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined I P quarticSample rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold I P quarticSample rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined I P quarticSample rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) := by
  norm_num [
    rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale,
    rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale,
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale,
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale,
    rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale,
    rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion,
    quarticSample, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, L.pow.pow_two, L.pow.pow_neg_one, zpow_ofNat, h1, h12, hr, hP1, hP2, hP6, hP26]

example :
    (AllConditionsHold FieldInterpretation.real PowerExtension.real quarticSample
      rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real quarticSample
        rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold FieldInterpretation.real PowerExtension.real quarticSample
      rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real quarticSample
        rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold FieldInterpretation.real PowerExtension.real quarticSample
      rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real quarticSample
        rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold FieldInterpretation.real PowerExtension.real quarticSample
      rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real quarticSample
        rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold FieldInterpretation.real PowerExtension.real quarticSample
      rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real quarticSample
        rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) := by
  exact quartic_scale_samples InterpretationLaws.real (by norm_num [real_root_defined_two_iff])
    (by norm_num [real_root_defined_two_iff]) Real.sqrt_one
    (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl (by norm_num))
    (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl (by norm_num))

example :
    (AllConditionsHold FieldInterpretation.complex PowerExtension.complex quarticSample
      rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex quarticSample
        rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold FieldInterpretation.complex PowerExtension.complex quarticSample
      rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex quarticSample
        rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold FieldInterpretation.complex PowerExtension.complex quarticSample
      rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex quarticSample
        rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold FieldInterpretation.complex PowerExtension.complex quarticSample
      rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex quarticSample
        rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) ∧
    (AllConditionsHold FieldInterpretation.complex PowerExtension.complex quarticSample
      rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.conditions ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex quarticSample
        rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansionQuarticScale.body) := by
  refine quartic_scale_samples InterpretationLaws.complex ⟨intValue_complex_two, Or.inl (by norm_num [Complex.slitPlane])⟩
    ⟨intValue_complex_two, Or.inl (by norm_num [Complex.slitPlane])⟩
    (by change (1 : ℂ) ^ ((2 : ℂ)⁻¹) = 1; simp) ?_ ?_ ?_ ?_
  all_goals intro p; exact Or.inl (by norm_num [Complex.slitPlane])

end OSR.Rubi
