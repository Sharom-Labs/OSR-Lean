module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules033To059
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section
noncomputable section

/-! # Cubic rewrites away from the zeros of the cancelled quadratic -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem eventually_ne_zero_cubic_cofactor {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {c d : 𝕜} (hc : c ≠ 0) (hd : d ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, c ^ 2 + -1 * c * d * v + d ^ 2 * v ^ 2 ≠ 0 := by
  have h : HasDerivAt (fun v => c ^ 2 + -1 * c * d * v + d ^ 2 * v ^ 2)
      (d * (2 * d * t - c)) t := by
    convert (((hasDerivAt_id' t).const_mul (-1 * c * d)).const_add (c ^ 2)).fun_add
      (((hasDerivAt_id' t).fun_pow 2).const_mul (d ^ 2)) using 1
    ring
  refine eventually_ne_zero_of_hasDerivAt h fun h0 => mul_ne_zero hd fun h1 => ?_
  have he : (2 * d * t - c) ^ 2 = -3 * c ^ 2 := by linear_combination 4 * h0
  rw [h1, zero_pow (by decide)] at he
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc) he.symm

/-- The cofactor `c² - c d x + d² x²` must not vanish where the rewritten integrand divides by it. -/
def rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros : CalculusRule := {rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting with
  id := "integration.rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros"
  excluded := [(.app2 .add (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2))))]}

/-- The registered meanings of the heads in the cubic rewrite. -/
def rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.heads : List HeadSemantics := rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.heads

private theorem x_power_times_polynomial_cubic_rewriting_excluded_points_isolated {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.conditions rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.body rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros, rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d at *
  obtain ⟨-, -, -, -, -, -, -, hc0, hd, -⟩ := hc
  exact eventually_ne_zero_cubic_cofactor hc0 hd x

private theorem x_power_times_polynomial_cubic_rewriting_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.conditions
      (undefinedAtZerosOf rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.body rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.excluded) rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.result rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.excluded (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros, rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "q" = q, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, -, -, -, hc0, hd, -⟩ := hc
  obtain ⟨⟨⟨⟨hm, hX⟩, h2⟩, h3⟩, h5⟩ := hF.self_of_nhds
  have h4 := L.pow.ne_zero _ _ h2
  have e1 : c ^ 3 + d ^ 3 * x ^ 3 = (c + d * x) * (c ^ 2 + -1 * c * d * x + d ^ 2
      * x ^ 2) := by ring
  rw [e1]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero h4 h5) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  have h7 := zpow_ne_zero k h5
  rw [p1.2, p2.2, p3.2, mul_zpow]
  refine ⟨⟨⟨p1.1, h3⟩, ⟨hm, hX⟩, p2.1, h7⟩, ?_⟩
  generalize (c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2) ^ k = B at *
  field_simp

theorem rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.heads rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.heads, rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.denominator], fun E _ =>
    ⟨x_power_times_polynomial_cubic_rewriting_excluded_points_isolated (PolynomialLawsNearPoint.complexWithHeads E),
      x_power_times_polynomial_cubic_rewriting_holds (PolynomialLawsNearPoint.complexWithHeads E)⟩⟩

/-- The cofactor `c² - c d x + d² x²` must not vanish where the rewritten integrand divides by it. -/
def rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros : CalculusRule := {rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting with
  id := "integration.rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros"
  excluded := [(.app2 .add (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2))))]}

/-- The registered meanings of the heads in the cubic rewrite. -/
def rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.heads : List HeadSemantics := rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.heads

private theorem polynomial_cubic_rewriting_excluded_points_isolated {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.conditions rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.body rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros, rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d at *
  obtain ⟨-, -, -, -, -, hc0, hd, -⟩ := hc
  exact eventually_ne_zero_cubic_cofactor hc0 hd x

private theorem polynomial_cubic_rewriting_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.conditions
      (undefinedAtZerosOf rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.body rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.excluded) rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.result rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.excluded (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros, rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "q" = q, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, -, hc0, hd, -⟩ := hc
  obtain ⟨⟨⟨hX, h2⟩, h3⟩, h5⟩ := hF.self_of_nhds
  have h4 := L.pow.ne_zero _ _ h2
  have e1 : c ^ 3 + d ^ 3 * x ^ 3 = (c + d * x) * (c ^ 2 + -1 * c * d * x + d ^ 2
      * x ^ 2) := by ring
  rw [e1]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero h4 h5) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  have h7 := zpow_ne_zero k h5
  rw [p1.2, p2.2, p3.2, mul_zpow]
  refine ⟨⟨⟨p1.1, h3⟩, hX, p2.1, h7⟩, ?_⟩
  generalize (c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2) ^ k = B at *
  field_simp

theorem rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.heads rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewritingAwayFromQuadraticZeros.heads, rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.denominator], fun E _ =>
    ⟨polynomial_cubic_rewriting_excluded_points_isolated (PolynomialLawsNearPoint.complexWithHeads E),
      polynomial_cubic_rewriting_holds (PolynomialLawsNearPoint.complexWithHeads E)⟩⟩

end OSR.Rubi
