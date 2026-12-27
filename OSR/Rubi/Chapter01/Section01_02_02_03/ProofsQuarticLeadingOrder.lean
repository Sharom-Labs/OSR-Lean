module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.3: leading-term reductions for quartic powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Once `x^t` is defined, every shift used in the leading-term reduction
is defined and uses the same value multiplied by the corresponding inverse power. -/
private theorem shift_leading_term [CharZero 𝕜] (L : InterpretationLaws I P)
    {x t e : 𝕜} (h : P.powDefined x t) (k : ℤ) (he : e = t + (k : 𝕜)) :
    P.powDefined x e ∧ P.pow x e = P.pow x t * x ^ k :=
  L.shift (v := x) 1 k h (by simp) (by simpa using he) (by simp)

/-- The printed leading monomial uses `4 * p`, not `p`, as its exponent of `x`. -/
def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder : CalculusRule := { rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:15"
  conditions := [.ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .defined (.pow (.var "c") (.var "p")),
    .int (.app2 .mul (.int 4) (.var "p"))] }

noncomputable def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.heads : List HeadSemantics := rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.conditions (undefinedAtZerosOf rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.body rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.excluded) rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.result rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨c1, c2, hc, k, hk⟩ := hc
  obtain ⟨⟨hd, hQ⟩, hx⟩ := hF
  have hbase := L.pow.int_defined x k hx
  rw [← hk] at hbase
  let u := d + e * x ^ 2
  let t := 4 * p
  have s1 : P.powDefined x (t + -1 * 1) ∧ P.pow x (t + -1 * 1) = P.pow x t * x⁻¹ := by
    simpa using shift_leading_term L hbase (-1) (show t + -1 * 1 = t + ((-1 : ℤ) : 𝕜) by simp)
  have s2 : P.powDefined x (t + -1 * 2) ∧ P.pow x (t + -1 * 2) = P.pow x t * (x ^ 2)⁻¹ := by
    simpa [zpow_neg] using shift_leading_term L hbase (-2) (show t + -1 * 2 = t + ((-2 : ℤ) : 𝕜) by simp)
  have s1' : t + -1 * 1 + -1 = t + -1 * 2 := by ring
  change P.powDefined u q at hd
  have hq1 : P.powDefined u (q + 1) ∧ P.pow u (q + 1) = P.pow u q * u := L.shift (v := u) (e := q + 1) (r := P.pow u q * u) 1 1 hd rfl (by ring) (by simp)
  have hq0 : q + 1 + -1 = q := by ring
  have hu : u ≠ 0 := L.pow.ne_zero _ _ hd
  change P.powDefined x t at hbase
  change P.powDefined c p at hc
  change t + 2 * q + 1 ≠ 0 at c2
  change P.powDefined (a + b * x ^ 2 + c * x ^ 4) p at hQ
  have hden := mul_ne_zero c1 c2
  simp only [show d + e * x ^ 2 = u from rfl, show 4 * p = t from rfl] at ⊢
  simp only [s1', s1, s2, hbase, hq1, hq0, hx, hd, hQ, hc, hden, hu, c1, c2, neg_eq_zero,
    inv_eq_zero, ne_eq, not_false_eq_true, mul_ne_zero_iff, and_true, true_and, pow_ne_zero]
  generalize P.pow u q = U
  generalize P.pow c p = C
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = V
  generalize P.pow x t = X
  generalize hD : t + 2 * q + 1 = D at *
  field_simp [hden, hx]
  subst D
  dsimp [u, t]
  ring

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.heads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.heads, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.heads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.heads, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

open OSR.Calculus in
/-- `rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.withConstantsOffCut with id := "integration.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut" }

/-- The heads of `rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut`. -/
noncomputable def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.heads

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.heads, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder_holds_off_all_cuts

/-- The printed leading monomial uses `4 * p`, not `p`, as its exponent of `x`. -/
def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder : CalculusRule := { rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
  id := "integration.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:16"
  conditions := [.ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .defined (.pow (.var "c") (.var "p")),
    .int (.app2 .mul (.int 4) (.var "p"))] }

noncomputable def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.heads : List HeadSemantics := rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.conditions (undefinedAtZerosOf rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.body rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.excluded) rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.result rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨c1, c2, hc, k, hk⟩ := hc
  obtain ⟨⟨hd, hQ⟩, hx⟩ := hF
  have hbase := L.pow.int_defined x k hx
  rw [← hk] at hbase
  let u := d + e * x ^ 2
  let t := 4 * p
  have s1 : P.powDefined x (t + -1 * 1) ∧ P.pow x (t + -1 * 1) = P.pow x t * x⁻¹ := by
    simpa using shift_leading_term L hbase (-1) (show t + -1 * 1 = t + ((-1 : ℤ) : 𝕜) by simp)
  have s2 : P.powDefined x (t + -1 * 2) ∧ P.pow x (t + -1 * 2) = P.pow x t * (x ^ 2)⁻¹ := by
    simpa [zpow_neg] using shift_leading_term L hbase (-2) (show t + -1 * 2 = t + ((-2 : ℤ) : 𝕜) by simp)
  have s1' : t + -1 * 1 + -1 = t + -1 * 2 := by ring
  change P.powDefined u q at hd
  have hq1 : P.powDefined u (q + 1) ∧ P.pow u (q + 1) = P.pow u q * u := L.shift (v := u) (e := q + 1) (r := P.pow u q * u) 1 1 hd rfl (by ring) (by simp)
  have hq0 : q + 1 + -1 = q := by ring
  have hu : u ≠ 0 := L.pow.ne_zero _ _ hd
  change P.powDefined x t at hbase
  change P.powDefined c p at hc
  change t + 2 * q + 1 ≠ 0 at c2
  change P.powDefined (a + c * x ^ 4) p at hQ
  have hden := mul_ne_zero c1 c2
  simp only [show d + e * x ^ 2 = u from rfl, show 4 * p = t from rfl] at ⊢
  simp only [s1', s1, s2, hbase, hq1, hq0, hx, hd, hQ, hc, hden, hu, c1, c2, neg_eq_zero,
    inv_eq_zero, ne_eq, not_false_eq_true, mul_ne_zero_iff, and_true, true_and, pow_ne_zero]
  generalize P.pow u q = U
  generalize P.pow c p = C
  generalize P.pow (a + c * x ^ 4) p = V
  generalize P.pow x t = X
  generalize hD : t + 2 * q + 1 = D at *
  field_simp [hden, hx]
  subst D
  dsimp [u, t]
  ring

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.heads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.heads, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.heads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.heads, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

open OSR.Calculus in
/-- `rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.withConstantsOffCut with id := "integration.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut" }

/-- The heads of `rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut`. -/
noncomputable def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.heads

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrderWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.heads, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder_holds_off_all_cuts

/-- The printed leading monomial is defined off the cut of `x` for any exponent. -/
def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut : CalculusRule := { rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:15"
  offCutComplex := [.var "x"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .defined (.pow (.var "c") (.var "p"))] }

noncomputable def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.heads : List HeadSemantics := rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut_holds_of_laws (E : HeadInterpretation ℂ)
 :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.conditions (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.body rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.offCutComplex) rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.excluded) rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.result rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut) rfl (by decide) fun env hc x hF => ?_
  have hd0 := (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  obtain ⟨hF, hcut⟩ := termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body (.var "x") _ hd0.1
  have hx : x ≠ 0 := Complex.slitPlane_ne_zero hcut
  simp only [rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, undefinedOnBranchCutsOf, zero_mul, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true, false_and, true_and, false_or] at hc
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, hc⟩ := hc
  obtain ⟨hd, hQ⟩ := hF
  have hbase : P.powDefined x (4 * p) := Or.inl hcut
  let u := d + e * x ^ 2
  let t := 4 * p
  have s1 : P.powDefined x (t + -1 * 1) ∧ P.pow x (t + -1 * 1) = P.pow x t * x⁻¹ := by
    simpa using shift_leading_term L hbase (-1) (show t + -1 * 1 = t + ((-1 : ℤ) : ℂ) by simp)
  have s2 : P.powDefined x (t + -1 * 2) ∧ P.pow x (t + -1 * 2) = P.pow x t * (x ^ 2)⁻¹ := by
    simpa [zpow_neg] using shift_leading_term L hbase (-2) (show t + -1 * 2 = t + ((-2 : ℤ) : ℂ) by simp)
  have s1' : t + -1 * 1 + -1 = t + -1 * 2 := by ring
  change P.powDefined u q at hd
  have hq1 : P.powDefined u (q + 1) ∧ P.pow u (q + 1) = P.pow u q * u := L.shift (v := u) (e := q + 1) (r := P.pow u q * u) 1 1 hd rfl (by ring) (by simp [P])
  have hq0 : q + 1 + -1 = q := by ring
  have hu : u ≠ 0 := L.pow.ne_zero _ _ hd
  change P.powDefined x t at hbase
  change P.powDefined c p at hc
  change t + 2 * q + 1 ≠ 0 at c2
  change P.powDefined (a + b * x ^ 2 + c * x ^ 4) p at hQ
  have hden := mul_ne_zero c1 c2
  simp only [show d + e * x ^ 2 = u from rfl, show 4 * p = t from rfl] at ⊢
  dsimp only [P] at s1 s2 hbase hq1 hd hQ hc
  simp only [s1', s1, s2, hbase, hq1, hq0, hx, hd, hQ, hc, hden, hu, c1, c2, neg_eq_zero,
    inv_eq_zero, ne_eq, not_false_eq_true, mul_ne_zero_iff, and_true, true_and, pow_ne_zero]
  generalize P.pow u q = U
  generalize P.pow c p = C
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = V
  generalize P.pow x t = X
  generalize hD : t + 2 * q + 1 = D at *
  field_simp [hden, hx]
  subst D
  dsimp [u, t]
  ring

/-- Instance: `p = 1/3`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.heads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.heads, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) ?_ (.inr rfl)
    rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut_holds_of_laws
  intro E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp only [DefinedWithPowers, exprValue, Function.update_self]
  exact ⟨.of_forall fun _ => trivial, HasNonzeroDerivativeNear.var t⟩

open OSR.Calculus in
/-- `rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.withConstantsOffCut with id := "integration.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut" }

/-- The heads of `rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut`. -/
noncomputable def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.heads

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.heads, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut_holds_off_all_cuts

/-- The printed leading monomial is defined off the cut of `x` for any exponent. -/
def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut : CalculusRule := { rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
  id := "integration.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:16"
  offCutComplex := [.var "x"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .defined (.pow (.var "c") (.var "p"))] }

noncomputable def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.heads : List HeadSemantics := rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut_holds_of_laws (E : HeadInterpretation ℂ)
 :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.conditions (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.body rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.offCutComplex) rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.excluded) rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.result rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut) rfl (by decide) fun env hc x hF => ?_
  have hd0 := (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  obtain ⟨hF, hcut⟩ := termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.body (.var "x") _ hd0.1
  have hx : x ≠ 0 := Complex.slitPlane_ne_zero hcut
  simp only [rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, undefinedOnBranchCutsOf, zero_mul, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true, false_and, true_and, false_or] at hc
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, hc⟩ := hc
  obtain ⟨hd, hQ⟩ := hF
  have hbase : P.powDefined x (4 * p) := Or.inl hcut
  let u := d + e * x ^ 2
  let t := 4 * p
  have s1 : P.powDefined x (t + -1 * 1) ∧ P.pow x (t + -1 * 1) = P.pow x t * x⁻¹ := by
    simpa using shift_leading_term L hbase (-1) (show t + -1 * 1 = t + ((-1 : ℤ) : ℂ) by simp)
  have s2 : P.powDefined x (t + -1 * 2) ∧ P.pow x (t + -1 * 2) = P.pow x t * (x ^ 2)⁻¹ := by
    simpa [zpow_neg] using shift_leading_term L hbase (-2) (show t + -1 * 2 = t + ((-2 : ℤ) : ℂ) by simp)
  have s1' : t + -1 * 1 + -1 = t + -1 * 2 := by ring
  change P.powDefined u q at hd
  have hq1 : P.powDefined u (q + 1) ∧ P.pow u (q + 1) = P.pow u q * u := L.shift (v := u) (e := q + 1) (r := P.pow u q * u) 1 1 hd rfl (by ring) (by simp [P])
  have hq0 : q + 1 + -1 = q := by ring
  have hu : u ≠ 0 := L.pow.ne_zero _ _ hd
  change P.powDefined x t at hbase
  change P.powDefined c p at hc
  change t + 2 * q + 1 ≠ 0 at c2
  change P.powDefined (a + c * x ^ 4) p at hQ
  have hden := mul_ne_zero c1 c2
  simp only [show d + e * x ^ 2 = u from rfl, show 4 * p = t from rfl] at ⊢
  dsimp only [P] at s1 s2 hbase hq1 hd hQ hc
  simp only [s1', s1, s2, hbase, hq1, hq0, hx, hd, hQ, hc, hden, hu, c1, c2, neg_eq_zero,
    inv_eq_zero, ne_eq, not_false_eq_true, mul_ne_zero_iff, and_true, true_and, pow_ne_zero]
  generalize P.pow u q = U
  generalize P.pow c p = C
  generalize P.pow (a + c * x ^ 4) p = V
  generalize P.pow x t = X
  generalize hD : t + 2 * q + 1 = D at *
  field_simp [hden, hx]
  subst D
  dsimp [u, t]
  ring

/-- Instance: `p = 1/3`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.heads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.heads, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) ?_ (.inr rfl)
    rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut_holds_of_laws
  intro E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp only [DefinedWithPowers, exprValue, Function.update_self]
  exact ⟨.of_forall fun _ => trivial, HasNonzeroDerivativeNear.var t⟩

open OSR.Calculus in
/-- `rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.withConstantsOffCut with id := "integration.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut" }

/-- The heads of `rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut`. -/
noncomputable def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.heads

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCutWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.heads, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut_holds_off_all_cuts

end OSR.Rubi
