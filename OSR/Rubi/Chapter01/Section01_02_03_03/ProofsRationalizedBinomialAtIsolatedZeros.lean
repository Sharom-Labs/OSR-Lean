module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.ReciprocalSquare
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rationalizing a binomial under minimal isolation conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

section

/-- Rationalize the binomial using only the exponent and isolation conditions. -/
def rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests : CalculusRule :=
  { rubi01_02_03_03Rule042TwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests",
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:34",
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .or (.ne (.var "n") (.int 0)) (.ne (.var "d") (.var "e"))] }

noncomputable def _root_.OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.heads := OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.conditions OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.body OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests, OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hor⟩ := hc
  have hd : ∀ᶠ y in 𝓝 x, P.powDefined y n := hN.mono fun y hy => by
    obtain ⟨⟨H, _⟩, _, _⟩ := hy
    exact H
  by_cases he : e = 0
  · have h := hN.self_of_nhds.1.2
    have hD : d ≠ 0 := L.pow.ne_zero _ _ (by simpa [he] using h)
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds] with y hy
    simpa [he] using And.intro hy hD
  by_cases hn : n = 0
  · have hde := hor.resolve_left (fun h => h hn)
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds] with y hy
    have hy0 := (L.toInterpretationLaws.pow_zero_exponent (L.pow.ne_zero _ _ hy)).2
    refine ⟨hy, ?_⟩
    simpa [hn, hy0, sub_eq_add_neg] using sub_ne_zero.mpr hde
  have hn1 : -e ≠ 0 := neg_ne_zero.mpr he
  have hp := hd.self_of_nhds
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      L.eventually_ne_zero_pow (d) (b := -e) hn1 hn hp] with y hy h
  exact ⟨hy, fun h0 => h (by linear_combination h0)⟩

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (reciprocal : ∀ u q, P.powDefined u q → P.powDefined u⁻¹ (-q) ∧ P.pow u⁻¹ (-q) = P.pow u q) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.conditions (undefinedAtZerosOf OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.body OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.excluded) OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.result OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.integrals := by
  refine L.linear_combination_holds_away_from_excluded OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.excluded (by decide) fun env hc x hN => ?_
  simp only [OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests, OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, _⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, _, Hx⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H10 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hn3 : -(P.pow x n * e) + d ≠ 0 := fun h => Hx (by linear_combination h)
  have hn4 : d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 = (-(P.pow x n * e) + d) * (P.pow x n
        * e + d) by ring]
    exact mul_ne_zero (hn3) (hn1)
  have hInv : d * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * e * P.pow x n
      * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹ = (d + e * P.pow x n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    generalize hD : d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 = D at *
    field_simp
    linear_combination hD
  obtain ⟨hDefined, hValue⟩ := reciprocal _ _ H8
  rw [hInv]
  simp only [neg_one_mul] at hn4 ⊢
  exact ⟨⟨⟨hp1.1, H10⟩, ⟨⟨hp1.1, hn4⟩, H7, hp1.1, hn4⟩, hDefined⟩,
    by rw [hValue]; ring⟩

private theorem real_reciprocal_power (E : HeadInterpretation ℝ) (u q : ℝ)
    (h : (PowerExtension.realWithHeads E).powDefined u q) :
    (PowerExtension.realWithHeads E).powDefined u⁻¹ (-q) ∧
      (PowerExtension.realWithHeads E).pow u⁻¹ (-q) = (PowerExtension.realWithHeads E).pow u q := by
  change RealPowerIsDefined u q at h
  change RealPowerIsDefined u⁻¹ (-q) ∧ u⁻¹ ^ (-q) = u ^ q
  rcases h with hp | ⟨hu, k, rfl⟩
  · exact ⟨.inl (inv_pos.mpr hp), by rw [Real.inv_rpow hp.le, Real.rpow_neg hp.le, inv_inv]⟩
  · have hk : - (k : ℝ) = ((-k : ℤ) : ℝ) := by push_cast; rfl
    rw [hk, Real.rpow_intCast, Real.rpow_intCast, inv_zpow, zpow_neg, inv_inv]
    exact ⟨.inr ⟨inv_ne_zero hu, -k, rfl⟩, rfl⟩

private theorem complex_reciprocal_power (E : HeadInterpretation ℂ) (u q : ℂ)
    (h : (PowerExtension.complexWithHeads E).powDefined u q) :
    (PowerExtension.complexWithHeads E).powDefined u⁻¹ (-q) ∧
      (PowerExtension.complexWithHeads E).pow u⁻¹ (-q) = (PowerExtension.complexWithHeads E).pow u q := by
  change (u ∈ Complex.slitPlane ∨ u ≠ 0 ∧ ∃ k : ℤ, q = k) at h
  change (u⁻¹ ∈ Complex.slitPlane ∨ u⁻¹ ≠ 0 ∧ ∃ k : ℤ, -q = k) ∧ u⁻¹ ^ (-q) = u ^ q
  rcases h with hu | ⟨hu, k, rfl⟩
  · have hu0 := Complex.slitPlane_ne_zero hu
    refine ⟨.inl (Section01_01_02_01.inv_mem_slitPlane_of_mem hu), ?_⟩
    rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hu0), Complex.cpow_def_of_ne_zero hu0,
      Complex.log_inv _ (Complex.mem_slitPlane_iff_arg.1 hu).1, neg_mul_neg]
  · have hk : - (k : ℂ) = ((-k : ℤ) : ℂ) := by push_cast; rfl
    rw [hk, Complex.cpow_intCast, Complex.cpow_intCast, inv_zpow, zpow_neg, inv_inv]
    exact ⟨.inr ⟨inv_ne_zero hu, -k, rfl⟩, rfl⟩

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads], fun E _ => ⟨rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (real_reciprocal_power E)⟩⟩

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads], fun E _ => ⟨rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (complex_reciprocal_power E)⟩⟩

end

/-- Constant unequal binomial terms permit the rewrite at order zero. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "e" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Rule042TwoBinomialPowersRewriting.conditions := by
  norm_num [rubi01_02_03_03Rule042TwoBinomialPowersRewritingWithFewerSelectionTests, rubi01_02_03_03Rule042TwoBinomialPowersRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq]

end OSR.Rubi
