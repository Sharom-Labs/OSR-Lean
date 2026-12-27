module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.3: leading-term reductions for quartic powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology



/-- Form the variable-dependent power on the positive base `x^4`. -/
def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower : CalculusRule := { rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:15"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "p")) (.app2 .mul (.pow (.pow (.var "x") (.int 4)) (.var "p")) (.pow (.var "x") (.int (-1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.var "p"))) (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.pow (.var "x") (.int 4)) (.var "p")) (.pow (.var "x") (.int (-2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "c") (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1))) (.pow (.pow (.var "x") (.int 4)) (.var "p"))))))]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .defined (.pow (.var "c") (.var "p"))] }

noncomputable def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower.heads : List HeadSemantics := rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower_holds_of_laws (E : HeadInterpretation ℝ)
 :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower.conditions (undefinedAtZerosOf rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower.body rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower.excluded) rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower.result rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower.integrals := by
  have L := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true, false_and, true_and, false_or] at hc
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, hc⟩ := hc
  obtain ⟨⟨hd, hQ⟩, hx⟩ := hF
  have hx4 : 0 < x ^ 4 := by positivity
  have hbase : P.powDefined (x ^ 4) p := by
    exact Or.inl hx4
  have hprev : P.powDefined (x ^ 4) (p + -1) ∧ P.pow (x ^ 4) (p + -1) = P.pow (x ^ 4) p * (x ^ 4)⁻¹ := by
    exact L.shift 1 (-1) hbase (by ring) (by push_cast; ring) (by simp [P])
  let u := d + e * x ^ 2
  let t := 4 * p
  change P.powDefined u q at hd
  have hq1 : P.powDefined u (q + 1) ∧ P.pow u (q + 1) = P.pow u q * u := L.shift (v := u) (e := q + 1) (r := P.pow u q * u) 1 1 hd rfl (by ring) (by simp [P])
  have hq0 : q + 1 + -1 = q := by ring
  have hu : u ≠ 0 := L.pow.ne_zero _ _ hd
  change P.powDefined c p at hc
  change t + 2 * q + 1 ≠ 0 at c2
  change P.powDefined (a + b * x ^ 2 + c * x ^ 4) p at hQ
  have hden := mul_ne_zero c1 c2
  change P.powDefined u q at hd
  simp only [show d + e * x ^ 2 = u from rfl, show 4 * p = t from rfl] at ⊢
  dsimp only [P] at hprev hbase hq1 hd hQ hc
  simp only [hprev, hbase, hq1, hq0, hx, hd, hQ, hc, hden, hu, c1, c2, neg_eq_zero,
    inv_eq_zero, ne_eq, not_false_eq_true, mul_ne_zero_iff, and_true, true_and, pow_ne_zero, zpow_neg, zpow_ofNat, zpow_neg_one]
  generalize P.pow u q = U
  generalize P.pow c p = C
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = V
  generalize P.pow (x ^ 4) p = X
  generalize hD : t + 2 * q + 1 = D at *
  field_simp [hden, hx]
  subst D
  dsimp [u, t]
  ring

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower.heads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower.heads, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower_holds_of_laws E⟩⟩

/-- Form the variable-dependent power on the positive base `x^4`. -/
def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower : CalculusRule := { rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
  id := "integration.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:16"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "p")) (.app2 .mul (.pow (.pow (.var "x") (.int 4)) (.var "p")) (.pow (.var "x") (.int (-1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.var "p"))) (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.pow (.var "x") (.int 4)) (.var "p")) (.pow (.var "x") (.int (-2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "c") (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1))) (.pow (.pow (.var "x") (.int 4)) (.var "p"))))))]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .defined (.pow (.var "c") (.var "p"))] }

noncomputable def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower.heads : List HeadSemantics := rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower_holds_of_laws (E : HeadInterpretation ℝ)
 :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower.conditions (undefinedAtZerosOf rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower.body rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower.excluded) rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower.result rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower.integrals := by
  have L := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true, false_and, true_and, false_or] at hc
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, hc⟩ := hc
  obtain ⟨⟨hd, hQ⟩, hx⟩ := hF
  have hx4 : 0 < x ^ 4 := by positivity
  have hbase : P.powDefined (x ^ 4) p := by
    exact Or.inl hx4
  have hprev : P.powDefined (x ^ 4) (p + -1) ∧ P.pow (x ^ 4) (p + -1) = P.pow (x ^ 4) p * (x ^ 4)⁻¹ := by
    exact L.shift 1 (-1) hbase (by ring) (by push_cast; ring) (by simp [P])
  let u := d + e * x ^ 2
  let t := 4 * p
  change P.powDefined u q at hd
  have hq1 : P.powDefined u (q + 1) ∧ P.pow u (q + 1) = P.pow u q * u := L.shift (v := u) (e := q + 1) (r := P.pow u q * u) 1 1 hd rfl (by ring) (by simp [P])
  have hq0 : q + 1 + -1 = q := by ring
  have hu : u ≠ 0 := L.pow.ne_zero _ _ hd
  change P.powDefined c p at hc
  change t + 2 * q + 1 ≠ 0 at c2
  change P.powDefined (a + c * x ^ 4) p at hQ
  have hden := mul_ne_zero c1 c2
  change P.powDefined u q at hd
  simp only [show d + e * x ^ 2 = u from rfl, show 4 * p = t from rfl] at ⊢
  dsimp only [P] at hprev hbase hq1 hd hQ hc
  simp only [hprev, hbase, hq1, hq0, hx, hd, hQ, hc, hden, hu, c1, c2, neg_eq_zero,
    inv_eq_zero, ne_eq, not_false_eq_true, mul_ne_zero_iff, and_true, true_and, pow_ne_zero, zpow_neg, zpow_ofNat, zpow_neg_one]
  generalize P.pow u q = U
  generalize P.pow c p = C
  generalize P.pow (a + c * x ^ 4) p = V
  generalize P.pow (x ^ 4) p = X
  generalize hD : t + 2 * q + 1 = D at *
  field_simp [hden, hx]
  subst D
  dsimp [u, t]
  ring

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower.heads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower.heads, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower_holds_of_laws E⟩⟩

end OSR.Rubi
