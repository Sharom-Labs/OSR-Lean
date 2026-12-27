module

public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Registry
public import OSR.Rubi.Chapter01.Section01_02_02_08.StatedRules007To021
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.MathlibImports
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.conditions rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.body rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨-, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hn1 : -e ≠ 0 := fun h => H6 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.conditions (undefinedAtZerosOf rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.body rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.excluded) rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.result rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨-, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, Hx⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H8 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H8
      (by push_cast; ring) (by rw [hb1])
  simp only [hp1.2]
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H9)
  refine ⟨⟨⟨⟨H7, hp1.1⟩, hn2⟩, ⟨H7, hp1.1⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize I.ext.fn "Px" [x] = X3 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.heads rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.heads, Heads.isPolynomial],
      fun E _ => ⟨rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E), rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.heads rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.heads, Heads.isPolynomial],
      fun E _ => ⟨rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E), rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.conditions rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.body rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨-, ⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hn1 : -e ≠ 0 := fun h => H5 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.conditions (undefinedAtZerosOf rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.body rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.excluded) rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.result rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨-, ⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, Hx⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H7 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb1])
  simp only [hp1.2]
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H8)
  refine ⟨⟨⟨⟨H6, hp1.1⟩, hn2⟩, ⟨H6, hp1.1⟩, hn2⟩, ?_⟩
  have hx1 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize I.ext.fn "Px" [x] = X3 at *
  generalize eD1 : a + c * x ^ 4 = D1 at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.heads rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.heads, Heads.isPolynomial],
      fun E _ => ⟨rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E), rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.heads rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.heads, Heads.isPolynomial],
      fun E _ => ⟨rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E), rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, hD⟩, h4⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have r := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => d + e * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C d + .C e * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := q + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨s1, x, trivial⟩, r.1⟩, p1.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (d + e * x) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p * r.2

theorem rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_02_08Rule007PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.result rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, hD⟩, h4⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have r := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => d + e * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C d + .C e * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := q + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨s1, x, trivial⟩, r.1⟩, p1.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (d + e * x) q * P.pow (a + c * x ^ 4) p * r.2

theorem rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_02_08Rule008PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, toInt?_ofNat,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, h4⟩, hD⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have r := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a + b * v ^ 2 + c * v ^ 4, fun v => (∃ n : ℤ,
      some 2 = some n ∧ (n < 0 → ¬v = 0)) ∧ ∃ n : ℤ, some 4 = some n ∧ (n < 0 → ¬v = 0)⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C b * .X ^ 2 + .C c * .X ^ 4, fun v => ⟨⟨natural_power_definedness_condition 2 v,
        natural_power_definedness_condition 4 v⟩, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := p + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨s1, x, ⟨natural_power_definedness_condition 2 x, natural_power_definedness_condition 4 x⟩⟩, r.1⟩, h4⟩, p1.1⟩, ?_⟩
  linear_combination P.pow (d + e * x) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p * r.2

theorem rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_02_08Rule009PolynomialTimesLinearPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.result rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, toInt?_ofNat,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, h4⟩, hD⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have r := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a + c * v ^ 4, fun v => ∃ n : ℤ,
      some 4 = some n ∧ (n < 0 → ¬v = 0)⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C c * .X ^ 4, fun v => ⟨natural_power_definedness_condition 4 v, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := p + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨s1, x, natural_power_definedness_condition 4 x⟩, r.1⟩, h4⟩, p1.1⟩, ?_⟩
  linear_combination P.pow (d + e * x) q * P.pow (a + c * x ^ 4) p * r.2

theorem rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_02_08Rule010PolynomialTimesLinearPowerTimesQuarticBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.body rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.result rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_eq_coefficients_of_natDegree_lt_three hC hf (natDegree_lt_succ_of_exponent_head_le L hX 2 (by rw [Nat.cast_ofNat]; exact h2)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, d2, and_true]
  rw [hv]
  have h5 := L.pow.ne_zero _ _ h3
  have p1 := L.shift (e := q + -1 * 1) 1 (-1) h3 rfl (by push_cast; ring) rfl
  refine ⟨⟨p1.1, h4⟩, ?_⟩
  rw [p1.2, zpow_one, zpow_neg_one]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  generalize P.pow (d + e * x) q = X
  generalize I.root _ 2 = Y
  generalize eA : d + e * x = A at *
  field_simp
  subst eA
  ring

theorem rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.conditions rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.body rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.result rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_eq_coefficients_of_natDegree_lt_three hC hf (natDegree_lt_succ_of_exponent_head_le L hX 2 (by rw [Nat.cast_ofNat]; exact h2)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, d2, and_true]
  rw [hv]
  have h5 := L.pow.ne_zero _ _ h3
  have p1 := L.shift (e := q + -1 * 1) 1 (-1) h3 rfl (by push_cast; ring) rfl
  refine ⟨⟨p1.1, h4⟩, ?_⟩
  rw [p1.2, zpow_one, zpow_neg_one]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  generalize P.pow (d + e * x) q = X
  generalize I.root _ 2 = Y
  generalize eA : d + e * x = A at *
  field_simp
  subst eA
  ring

theorem rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion_excluded_points_isolated [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨-, -, -, -, -, he, -⟩ := hc
  filter_upwards [eventually_ne_zero_linear d (b := -1 * e)
    (mul_ne_zero (neg_ne_zero.2 one_ne_zero) he) x] with y hy using hy

theorem rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.conditions
      (undefinedAtZerosOf rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.excluded) rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, hR, hD⟩, h3⟩ := hN.self_of_nhds
  obtain ⟨h4, h5⟩ := mul_ne_zero_iff.1 hD
  have hf := (hP _ _).1 h1
  have hv := eval_eq_coefficients_of_natDegree_lt_four hC hf (natDegree_lt_succ_of_exponent_head_le L hX 3 (by rw [Nat.cast_ofNat]; exact h2)) x
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2 d3
  have h6 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = (d + e * x) * (d + -1 * e * x) := by ring
  have h7 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := h6 ▸ mul_ne_zero h4 h3
  simp only [s1, d0, d1, d2, d3, true_and, and_true]
  rw [hv]
  refine ⟨⟨⟨hR, mul_ne_zero h7 h5⟩, hR, mul_ne_zero h7 h5⟩, ?_⟩
  rw [h6]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [3] = c3 at *
  generalize I.root _ 2 = Y at *
  generalize eA : d + e * x = A at *
  generalize eB : d + -1 * e * x = B at *
  field_simp
  subst eA eB
  ring

theorem rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    ⟨rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion_excluded_points_isolated (PolynomialLawsNearPoint.realWithHeads E),
      rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    ⟨rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion_excluded_points_isolated (PolynomialLawsNearPoint.complexWithHeads E),
      rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule018PolynomialOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion_excluded_points_isolated [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.body rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨-, -, -, -, -, he, -⟩ := hc
  filter_upwards [eventually_ne_zero_linear d (b := -1 * e)
    (mul_ne_zero (neg_ne_zero.2 one_ne_zero) he) x] with y hy using hy

theorem rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.conditions
      (undefinedAtZerosOf rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.body rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.excluded) rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.result rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, hR, hD⟩, h3⟩ := hN.self_of_nhds
  obtain ⟨h4, h5⟩ := mul_ne_zero_iff.1 hD
  have hf := (hP _ _).1 h1
  have hv := eval_eq_coefficients_of_natDegree_lt_four hC hf (natDegree_lt_succ_of_exponent_head_le L hX 3 (by rw [Nat.cast_ofNat]; exact h2)) x
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2 d3
  have h6 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = (d + e * x) * (d + -1 * e * x) := by ring
  have h7 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := h6 ▸ mul_ne_zero h4 h3
  simp only [s1, d0, d1, d2, d3, true_and, and_true]
  rw [hv]
  refine ⟨⟨⟨hR, mul_ne_zero h7 h5⟩, hR, mul_ne_zero h7 h5⟩, ?_⟩
  rw [h6]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [3] = c3 at *
  generalize I.root _ 2 = Y at *
  generalize eA : d + e * x = A at *
  generalize eB : d + -1 * e * x = B at *
  field_simp
  subst eA eB
  ring

theorem rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    ⟨rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion_excluded_points_isolated (PolynomialLawsNearPoint.realWithHeads E),
      rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    ⟨rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion_excluded_points_isolated (PolynomialLawsNearPoint.complexWithHeads E),
      rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule019PolynomialOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads]) _ rfl)⟩⟩

end

end OSR.Rubi
